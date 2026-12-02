import OMAStatements.S_mo_98449
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

namespace OMA.Mo98449

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Finite-dimensional interpolation in the continuous dual, as in Lemma 7.5
of Acuaviva and Acuaviva, arXiv:2607.17388. -/
theorem finiteDualInterpolation (F : Submodule 𝕜 (X →L[𝕜] 𝕜))
    [FiniteDimensional 𝕜 F] (φ : Module.Dual 𝕜 F) {C ε : ℝ}
    (hC : 0 ≤ C) (hφ : ∀ f : F, ‖φ f‖ ≤ C * ‖f‖) (hε : 0 < ε) :
    ∃ x : X, (∀ f : F, (f : X →L[𝕜] 𝕜) x = φ f) ∧ ‖x‖ < C + ε := by
  let includeFunctional : F →ₗ[𝕜] Module.Dual 𝕜 X :=
    { toFun := fun f => (f : X →L[𝕜] 𝕜).toLinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let restrictEval := includeFunctional.flip
  have eval_apply (x : X) (f : F) : restrictEval x f = (f : X →L[𝕜] 𝕜) x := rfl
  have eval_surj : Function.Surjective restrictEval := by
    refine (LinearMap.flip_surjective_iff₁ (K := 𝕜) (V₁ := ↥F) (V₂ := X)
      (B := includeFunctional)).mpr ?_
    intro f g h
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    exact LinearMap.congr_fun h
  let K := LinearMap.ker restrictEval
  let induced : (X ⧸ K) ≃ₗ[𝕜] Module.Dual 𝕜 F :=
    restrictEval.quotKerEquivOfSurjective eval_surj
  let z := induced.symm φ
  have eval_eq (x : X) : induced (K.mkQ x) = restrictEval x := rfl
  have hnorm : ‖z‖ ≤ C := by
    obtain ⟨g, hg, hgz⟩ := exists_dual_vector'' 𝕜 z
    have : Module.Free 𝕜 ↥F := Module.Free.of_divisionRing 𝕜 ↥F
    have : Module.IsReflexive 𝕜 ↥F := Module.IsReflexive.of_finite_of_free 𝕜 ↥F
    obtain ⟨f, hf⟩ := (Module.evalEquiv 𝕜 ↥F).surjective
      (g.toLinearMap.comp induced.symm.toLinearMap)
    have eval_f (ψ : Module.Dual 𝕜 F) : ψ f = g (induced.symm ψ) := by
      simpa only [Module.evalEquiv_apply, Module.Dual.eval_apply, LinearMap.comp_apply,
        ContinuousLinearMap.coe_coe, LinearEquiv.coe_coe] using LinearMap.congr_fun hf ψ
    have feval (x : X) : (f : X →L[𝕜] 𝕜) x = g (K.mkQ x) := by
      calc
        (f : X →L[𝕜] 𝕜) x = (induced (K.mkQ x)) f := by rw [eval_eq, eval_apply]
        _ = g (induced.symm (induced (K.mkQ x))) := eval_f _
        _ = g (K.mkQ x) := by rw [LinearEquiv.symm_apply_apply]
    have fnorm : ‖f‖ ≤ 1 := by
      change ‖(f : X →L[𝕜] 𝕜)‖ ≤ 1
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
      rw [feval, one_mul]
      exact (g.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hg (norm_nonneg _)).trans
        (by rw [one_mul]; exact Submodule.Quotient.norm_mk_le K x))
    calc
      ‖z‖ = ‖g z‖ := by rw [hgz, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
      _ = ‖φ f‖ := congrArg norm (eval_f φ).symm
      _ ≤ C * ‖f‖ := hφ f
      _ ≤ C := by simpa only [mul_one] using mul_le_mul_of_nonneg_left fnorm hC
  obtain ⟨x, hx, hxnorm⟩ := Submodule.Quotient.norm_mk_lt z hε
  have hxev : restrictEval x = φ := by
    rw [← eval_eq, show K.mkQ x = z from hx]
    exact induced.apply_symm_apply φ
  exact ⟨x, fun f => by rw [← eval_apply, hxev],
    hxnorm.trans_le (add_le_add_left hnorm ε)⟩

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

theorem exists_in_ker_not_mem_span {V W 𝕜 : Type*} [Field 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W] [FiniteDimensional 𝕜 W]
    (hV : ¬FiniteDimensional 𝕜 V) (g : V →ₗ[𝕜] W) {ι : Type*} [Finite ι] (v : ι → V) :
    ∃ a : V, a ∈ LinearMap.ker g ∧ a ∉ Submodule.span 𝕜 (Set.range v) := by
  by_contra! h
  have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range v)) :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range v)
  have : FiniteDimensional 𝕜 (LinearMap.ker g) := Submodule.finiteDimensional_of_le
    (show LinearMap.ker g ≤ Submodule.span 𝕜 (Set.range v) from h)
  have : FiniteDimensional 𝕜 (V ⧸ LinearMap.ker g) :=
    FiniteDimensional.of_injective g.quotKerEquivRange.toLinearMap g.quotKerEquivRange.injective
  exact hV (Module.Finite.of_submodule_quotient (LinearMap.ker g))

structure InterpolationStage (E : Submodule 𝕜 (X →L[𝕜] 𝕜))
    (u : E →ₗ[𝕜] Y →ₗ[𝕜] 𝕜) (y : ℕ → Y) (C : ℝ) (n : ℕ) where
  functionals : Fin n → E
  vectors : Fin n → X
  independent : LinearIndependent 𝕜 functionals
  bound : ∀ i, ‖vectors i‖ ≤ 2 * C * ‖y i‖
  interpolates : ∀ i j, (functionals i : X →L[𝕜] 𝕜) (vectors j) = u (functionals i) (y j)

theorem InterpolationStage.extend {E : Submodule 𝕜 (X →L[𝕜] 𝕜)}
    (hE : ¬FiniteDimensional 𝕜 E) {u : E →ₗ[𝕜] Y →ₗ[𝕜] 𝕜} {y : ℕ → Y} {C : ℝ}
    (hC : 0 ≤ C) (hu : ∀ f : E, ∀ v : Y, ‖u f v‖ ≤ C * ‖f‖ * ‖v‖)
    {n : ℕ} (stage : InterpolationStage E u y C n) :
    ∃ next : InterpolationStage E u y C (n + 1),
      (∀ i : Fin n, next.functionals i.castSucc = stage.functionals i) ∧
      ∀ i : Fin n, next.vectors i.castSucc = stage.vectors i := by
  let F := Submodule.span 𝕜 (Set.range fun i => (stage.functionals i : X →L[𝕜] 𝕜))
  have hF : F ≤ E := Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun i =>
    (stage.functionals i).property
  have : FiniteDimensional 𝕜 F := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
  let φ : Module.Dual 𝕜 F := (u.flip (y n)).comp (Submodule.inclusion hF)
  have hφ (f : F) : ‖φ f‖ ≤ (C * ‖y n‖) * ‖f‖ := by
    calc
      ‖φ f‖ ≤ C * ‖f‖ * ‖y n‖ := hu (Submodule.inclusion hF f) (y n)
      _ = (C * ‖y n‖) * ‖f‖ := mul_right_comm _ _ _
  have hx : ∃ x : X, ‖x‖ ≤ 2 * C * ‖y n‖ ∧ ∀ i : Fin n,
      (stage.functionals i : X →L[𝕜] 𝕜) x = u (stage.functionals i) (y n) := by
    rcases (mul_nonneg hC (norm_nonneg (y n))).eq_or_lt with hzero | hpos
    · refine ⟨0, ?_, fun i => ?_⟩
      · simp [mul_assoc, ← hzero]
      · have h := hφ ⟨stage.functionals i, Submodule.subset_span (Set.mem_range_self i)⟩
        rw [← hzero, zero_mul] at h
        simp only [map_zero]
        exact (norm_le_zero_iff.mp h).symm
    · obtain ⟨x, heval, hnorm⟩ := finiteDualInterpolation F φ hpos.le hφ hpos
      refine ⟨x, le_of_lt (hnorm.trans_eq ?_), fun i =>
        heval ⟨stage.functionals i, Submodule.subset_span (Set.mem_range_self i)⟩⟩
      ring
  obtain ⟨x, hxbound, hxmatches⟩ := hx
  let vectors : Fin (n + 1) → X := Fin.snoc stage.vectors x
  let e : E →ₗ[𝕜] Module.Dual 𝕜 X :=
    { toFun := fun f => (f : X →L[𝕜] 𝕜).toLinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let compare : E →ₗ[𝕜] Fin (n + 1) → 𝕜 := LinearMap.pi fun j =>
    e.flip (vectors j) - u.flip (y j)
  obtain ⟨f, hf, hfnew⟩ := exists_in_ker_not_mem_span
    (V := ↥E) (W := Fin (n + 1) → 𝕜) (𝕜 := 𝕜) (ι := Fin n) hE compare stage.functionals
  let functionals : Fin (n + 1) → E := Fin.snoc stage.functionals f
  have hfmatch (j : Fin (n + 1)) : (f : X →L[𝕜] 𝕜) (vectors j) = u f (y j) := by
    have hj : compare f j = 0 := congrFun (LinearMap.mem_ker.mp hf) j
    exact sub_eq_zero.mp hj
  have nextBound (j : Fin (n + 1)) : ‖vectors j‖ ≤ 2 * C * ‖y j‖ := by
    cases j using Fin.lastCases with
    | last => simpa only [vectors, Fin.snoc_last, Fin.val_last] using hxbound
    | cast j => simpa only [vectors, Fin.snoc_castSucc, Fin.val_castSucc] using stage.bound j
  have nextInterpolates (i j : Fin (n + 1)) :
      (functionals i : X →L[𝕜] 𝕜) (vectors j) = u (functionals i) (y j) := by
    cases i using Fin.lastCases with
    | last => simpa only [functionals, Fin.snoc_last] using hfmatch j
    | cast i =>
        cases j using Fin.lastCases with
        | last =>
            simpa only [functionals, vectors, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_last]
              using hxmatches i
        | cast j =>
            simpa only [functionals, vectors, Fin.snoc_castSucc, Fin.val_castSucc]
              using stage.interpolates i j
  have nextIndependent : LinearIndependent 𝕜 functionals :=
    (linearIndependent_finSnoc (K := 𝕜) (V := ↥E) (v := stage.functionals) (x := f)).mpr
      ⟨stage.independent, hfnew⟩
  let extension : InterpolationStage E u y C (n + 1) :=
    ⟨functionals, vectors, nextIndependent, nextBound, nextInterpolates⟩
  refine ⟨extension, ?_, ?_⟩
  · intro i
    change functionals i.castSucc = stage.functionals i
    exact Fin.snoc_castSucc (α := fun _ => ↥E) f stage.functionals i
  · intro i
    change vectors i.castSucc = stage.vectors i
    exact Fin.snoc_castSucc (α := fun _ => X) x stage.vectors i

theorem coherentPrefixes {α : Type*} (p : (n : ℕ) → Fin n → α)
    (h : ∀ n (i : Fin n), p (n + 1) i.castSucc = p n i) (n : ℕ) (i : Fin n) :
    p n i = p (i.val + 1) (Fin.last i.val) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rfl
      · exact (h n j).trans (ih j)

/-- The diagonal construction in Lemma 7.6. A single linearly independent
sequence of functionals agrees with the prescribed evaluation on every
interpolating vector, with a bound uniform in the stage of the construction. -/
theorem countableDualInterpolation (E : Submodule 𝕜 (X →L[𝕜] 𝕜))
    (hE : ¬FiniteDimensional 𝕜 E) (u : E →ₗ[𝕜] Y →ₗ[𝕜] 𝕜) (y : ℕ → Y) {C : ℝ}
    (hC : 0 ≤ C) (hu : ∀ f : E, ∀ v : Y, ‖u f v‖ ≤ C * ‖f‖ * ‖v‖) :
    ∃ (f : ℕ → E) (x : ℕ → X), LinearIndependent 𝕜 f ∧
      (∀ j, ‖x j‖ ≤ 2 * C * ‖y j‖) ∧
      ∀ i j, (f i : X →L[𝕜] 𝕜) (x j) = u (f i) (y j) := by
  classical
  choose next hnext using fun (n : ℕ) (p : InterpolationStage E u y C n) => p.extend hE hC hu
  let empty : InterpolationStage E u y C 0 :=
    { functionals := Fin.elim0
      vectors := Fin.elim0
      independent := linearIndependent_empty_type
      bound := fun i => Fin.elim0 i
      interpolates := fun i => Fin.elim0 i }
  let stages (n : ℕ) : InterpolationStage E u y C n :=
    Nat.rec empty (fun n p => next n p) n
  let f (i : ℕ) := (stages (i + 1)).functionals (Fin.last i)
  let x (i : ℕ) := (stages (i + 1)).vectors (Fin.last i)
  have hf (n : ℕ) (i : Fin n) : (stages n).functionals i = f i :=
    coherentPrefixes (fun n => (stages n).functionals) (fun n i => (hnext n (stages n)).1 i) n i
  have hx (n : ℕ) (i : Fin n) : (stages n).vectors i = x i :=
    coherentPrefixes (fun n => (stages n).vectors) (fun n i => (hnext n (stages n)).2 i) n i
  refine ⟨f, x, ?_, fun j => (stages (j + 1)).bound (Fin.last j), fun i j => ?_⟩
  · rw [linearIndependent_iff_finset_linearIndependent]
    intro s
    let n := s.sup id + 1
    let e (i : s) : Fin n := ⟨i.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩
    have hinj : Function.Injective e := fun _ _ he => Subtype.ext (congrArg Fin.val he)
    have heq : (stages n).functionals ∘ e = f ∘ (Subtype.val : s → ℕ) :=
      funext fun i => hf n (e i)
    exact heq ▸ (stages n).independent.comp e hinj
  · let n := max i j + 1
    let a : Fin n := ⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩
    let b : Fin n := ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩
    simpa only [hf n a, hx n b] using (stages n).interpolates a b

open Filter Function Topology TopologicalSpace

/-- Bounded lifts of a dense sequence suffice for surjectivity onto a quotient.
Geometric corrections take place in the quotient's domain, so there is no need
to build a continuous choice of lifts. -/
theorem surjective_of_dense_lifts {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    [CompleteSpace X] (q : Y →L[𝕜] P) (hq : Surjective q) (S : X →L[𝕜] P)
    (y : ℕ → Y) (hy : DenseRange y) (x : ℕ → X) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ n, ‖x n‖ ≤ C * ‖y n‖) (hlift : ∀ n, S (x n) = q (y n)) :
    Surjective S := by
  have approximate (v : Y) : ∃ w : Y, ∃ a : X,
      ‖v - w‖ ≤ (1 / 2 : ℝ) * ‖v‖ ∧ ‖a‖ ≤ (2 * C) * ‖v‖ ∧ S a = q w := by
    by_cases hv : v = 0
    · subst v
      exact ⟨0, 0, by simp⟩
    obtain ⟨j, hj⟩ := hy.exists_dist_lt v (half_pos (norm_pos_iff.mpr hv))
    have hdist : ‖v - y j‖ < (1 / 2 : ℝ) * ‖v‖ := by
      rw [← dist_eq_norm]
      linarith
    have hwnorm : ‖y j‖ ≤ 2 * ‖v‖ := calc
      ‖y j‖ = ‖v - (v - y j)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖v‖ + ‖v - y j‖ := norm_sub_le _ _
      _ ≤ 2 * ‖v‖ := by linarith [norm_nonneg v]
    exact ⟨y j, x j, hdist.le, by
      simpa only [mul_left_comm, mul_assoc] using (hbound j).trans
        (mul_le_mul_of_nonneg_left hwnorm hC), hlift j⟩
  choose w a ha using approximate
  let r (v : Y) := v - w v
  intro p
  obtain ⟨v, rfl⟩ := hq p
  have hr (n : ℕ) : ‖r^[n] v‖ ≤ (1 / 2 : ℝ)^n * ‖v‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [iterate_succ_apply', pow_succ', mul_assoc]
        exact (ha (r^[n] v)).1.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  let b (n : ℕ) := a (r^[n] v)
  have hb (n : ℕ) : ‖b n‖ ≤ (1 / 2 : ℝ)^n * ((2 * C) * ‖v‖) := by
    calc
      ‖b n‖ ≤ (2 * C) * ‖r^[n] v‖ := (ha _).2.1
      _ ≤ (2 * C) * ((1 / 2 : ℝ)^n * ‖v‖) :=
        mul_le_mul_of_nonneg_left (hr n) (mul_nonneg (by norm_num) hC)
      _ = _ := mul_left_comm _ _ _
  have hsum : Summable b := Summable.of_norm <|
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb
      (summable_geometric_two.mul_right _)
  have htel (n : ℕ) : S (∑ i ∈ Finset.range n, b i) = q (v - r^[n] v) := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, map_add, ih, show S (b n) = q (w (r^[n] v)) from (ha _).2.2,
          ← map_add, iterate_succ_apply']
        congr 1
        dsimp only [r]
        abel
  have hrzero : Tendsto (fun n => r^[n] v) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hr ?_
    rw [← zero_mul ‖v‖]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul tendsto_const_nhds
  have hleft : Tendsto (fun n => S (∑ i ∈ Finset.range n, b i)) atTop (𝓝 (S (∑' n, b n))) :=
    (S.continuous.tendsto (∑' n, b n)).comp hsum.hasSum.tendsto_sum_nat
  simp only [htel] at hleft
  have hconst : Tendsto (fun _ : ℕ => v) atTop (𝓝 v) := tendsto_const_nhds
  have hright := (q.continuous.tendsto (v - 0)).comp (hconst.sub hrzero)
  exact ⟨∑' n, b n, by simpa only [sub_zero] using tendsto_nhds_unique hleft hright⟩

set_option maxHeartbeats 600000 in
/-- If the adjoint is bounded below on an infinite-dimensional subspace, a
quotient of the range space of infinite dimension is covered by the operator.
Only completeness of the domain and separability of the range are used. -/
theorem quotient_surjectivity_of_adjoint_boundedBelow [CompleteSpace X] [SeparableSpace Y]
    (T : X →L[𝕜] Y) (Z : Submodule 𝕜 (Y →L[𝕜] 𝕜)) (hZ : ¬FiniteDimensional 𝕜 Z)
    {c : ℝ} (hc : 0 < c) (hbound : ∀ z : Z,
      c * ‖z‖ ≤ ‖(z : Y →L[𝕜] 𝕜).comp T‖) :
    ∃ M : Submodule 𝕜 Y, IsClosed (M : Set Y) ∧ ¬FiniteDimensional 𝕜 (Y ⧸ M) ∧
      Surjective (fun x : X => M.mkQ (T x)) := by
  let restrictAdjoint : Z →ₗ[𝕜] X →L[𝕜] 𝕜 :=
    ((ContinuousLinearMap.compL 𝕜 X Y 𝕜).flip T).toLinearMap.comp Z.subtype
  have hr : Injective restrictAdjoint := by
    apply (injective_iff_map_eq_zero _).2
    intro z hz
    have h := hbound z
    change restrictAdjoint z = 0 at hz
    change c * ‖z‖ ≤ ‖restrictAdjoint z‖ at h
    rw [hz, norm_zero] at h
    have hnorm : ‖z‖ ≤ 0 := nonpos_of_mul_nonpos_right h hc
    apply Subtype.ext
    change (z : Y →L[𝕜] 𝕜) = 0
    exact (norm_le_zero_iff (a := (z : Y →L[𝕜] 𝕜))).mp hnorm
  let E := LinearMap.range restrictAdjoint
  let e : Z ≃ₗ[𝕜] E := LinearEquiv.ofInjective restrictAdjoint hr
  have hE : ¬FiniteDimensional 𝕜 E := by
    intro h
    exact hZ (FiniteDimensional.of_injective (K := 𝕜) (V := ↥Z) (V₂ := ↥E)
      e.toLinearMap e.injective)
  let forget : (Y →L[𝕜] 𝕜) →ₗ[𝕜] Module.Dual 𝕜 Y :=
    { toFun := fun g => g.toLinearMap, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let inverse := Z.subtype.comp e.symm.toLinearMap
  let u := forget.comp inverse
  have heval (f : E) (x : X) : (f : X →L[𝕜] 𝕜) x = u f (T x) := by
    change (f : X →L[𝕜] 𝕜) x = (restrictAdjoint (e.symm f)) x
    exact congrArg (fun a : E => (a : X →L[𝕜] 𝕜) x) (e.apply_symm_apply f).symm
  have hu (f : E) (v : Y) : ‖u f v‖ ≤ c⁻¹ * ‖f‖ * ‖v‖ := by
    have hn : c * ‖e.symm f‖ ≤ ‖f‖ := by
      have h := hbound (e.symm f)
      change c * ‖e.symm f‖ ≤ ‖(e (e.symm f) : X →L[𝕜] 𝕜)‖ at h
      change c * ‖e.symm f‖ ≤ ‖(f : X →L[𝕜] 𝕜)‖
      simpa only [LinearEquiv.apply_symm_apply] using h
    calc
      ‖u f v‖ ≤ ‖e.symm f‖ * ‖v‖ := (inverse f).le_opNorm v
      _ ≤ c⁻¹ * ‖f‖ * ‖v‖ := mul_le_mul_of_nonneg_right
        ((le_inv_mul_iff₀ hc).2 hn) (norm_nonneg v)
  obtain ⟨y, hy⟩ := exists_dense_seq Y
  obtain ⟨f, x, hf, hx, hfx⟩ := countableDualInterpolation E hE u y (inv_nonneg.mpr hc.le) hu
  let g (i : ℕ) := inverse (f i)
  let M := ⨅ i, (g i).ker
  have hM : IsClosed (M : Set Y) := by
    have hcoe : (M : Set Y) = ⋂ i, ((g i).ker : Set Y) := Submodule.coe_iInf _
    rw [hcoe]
    exact isClosed_iInter fun i => (g i).isClosed_ker
  have hker (i : ℕ) : M ≤ (g i).ker := iInf_le _ i
  have hinfinite : ¬FiniteDimensional 𝕜 (Y ⧸ M) := by
    intro hfinite
    let lifted (i : ℕ) : Module.Dual 𝕜 (Y ⧸ M) := M.liftQ (g i).toLinearMap (hker i)
    have hlinear : LinearIndependent 𝕜 lifted := by
      refine (linearIndependent_iff' (R := 𝕜) (v := lifted)).2 ?_
      intro s coefficients hsum i hi
      refine (linearIndependent_iff' (R := 𝕜) (v := f)).1 hf s coefficients ?_ i hi
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro z
      let evaluate : E →ₗ[𝕜] 𝕜 := (ContinuousLinearMap.apply 𝕜 𝕜 z).toLinearMap.comp E.subtype
      change evaluate (∑ j ∈ s, coefficients j • f j) = 0
      simp only [map_sum, map_smul]
      calc
        _ = ∑ j ∈ s, coefficients j • lifted j (M.mkQ (T z)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          exact congrArg (coefficients j • ·) (heval (f j) z)
        _ = 0 := by
          simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply] using
            LinearMap.congr_fun hsum (M.mkQ (T z))
    exact Module.Finite.not_linearIndependent_of_infinite lifted hlinear
  have hq (j : ℕ) : M.mkQ (T (x j)) = M.mkQ (y j) := by
    apply (Submodule.Quotient.eq M).2
    refine (Submodule.mem_iInf (fun i => (g i).ker)).mpr fun i => ?_
    change g i (T (x j) - y j) = 0
    rw [map_sub, sub_eq_zero]
    exact (heval (f i) (x j)).symm.trans (hfx i j)
  have hsurj := surjective_of_dense_lifts M.mkQL M.mkQ_surjective (M.mkQL.comp T) y hy x
    (mul_nonneg (by norm_num) (inv_nonneg.mpr hc.le)) hx hq
  exact ⟨M, hM, hinfinite, hsurj⟩

end OMA.Mo98449

-- Kevin Beanland's implication follows by contraposition. A lower bound on the
-- adjoint produces a closed subspace of infinite codimension with surjective quotient.
theorem OMA.solution : type_of% @OMA.S_mo_98449.main := by
  intro 𝕜 _ X Y _ _ _ _ _ _ _ _ _ _ T hT Z _ hZ hLower
  obtain ⟨c, hc, hbound⟩ := hLower
  obtain ⟨M, hM, hInfinite, hSurj⟩ :=
    OMA.Mo98449.quotient_surjectivity_of_adjoint_boundedBelow T Z hZ hc hbound
  exact hT M hM hInfinite hSurj
