-- Prove2me | solution 1 for GaussRepeaterNoGo.block_record_filter_reduction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T10:08:49.237306+00:00
-- url     : https://prove2.me/submissions/58055f8b-0a44-4154-8baa-c07725e75eb2

import Mathlib
import Definitions.hex_8d.hex_51.Def_GaussRepeaterNoGo_Capacity

open MeasureTheory Matrix
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsTraceClassChannel)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel)

open scoped ENNReal ComplexOrder
open Matrix
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsDensity NuclearExpansion tensorApply IsTraceClassChannel State)

namespace GaussRepeaterNoGo.ChoiCodeReduction

private theorem realTwo : 0 < (2 : ℝ≥0∞).toReal := by norm_num

private def restrictVector {I J : Type} (e : J → I) (he : Function.Injective e) (v : Hilbert I) : Hilbert J :=
  ⟨fun j => v (e j), (memℓp_gen_iff realTwo).mpr (((memℓp_gen_iff realTwo).mp v.property).comp_injective he)⟩

private theorem norm_restrictVector {I J : Type} (e : J → I) (he : Function.Injective e) (v : Hilbert I) :
    ‖restrictVector e he v‖ ≤ ‖v‖ := by
  apply lp.norm_le_of_tsum_le realTwo (norm_nonneg v)
  rw [lp.norm_rpow_eq_tsum realTwo v]
  have hs := (memℓp_gen_iff realTwo).mp v.property
  exact (hs.comp_injective he).tsum_le_tsum_of_inj e he (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) (fun _ => le_rfl) hs

/-- A rectangular corner with injective row and column maps is trace class. -/
theorem traceClass_corner {I J : Type} {X : Matrix I I ℂ} (hX : IsTraceClass X)
    (e f : J → I) (he : Function.Injective e) (hf : Function.Injective f) : IsTraceClass (X.submatrix e f) := by
  obtain ⟨R⟩ := hX
  refine ⟨⟨fun n => restrictVector e he (R.left n), fun n => restrictVector f hf (R.right n), ?_, ?_⟩⟩
  · apply Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) _ R.summable
    intro n
    exact mul_le_mul (norm_restrictVector e he (R.left n)) (norm_restrictVector f hf (R.right n))
      (norm_nonneg _) (norm_nonneg _)
  · intro i j
    exact R.coefficients (e i) (f j)

private theorem coefficients_abs_summable {I : Type} {X : Matrix I I ℂ} (R : NuclearExpansion X) (i j : I) :
    Summable (fun n => ‖R.left n i * star (R.right n j)‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) R.summable
  rw [norm_mul, norm_star]
  exact mul_le_mul (lp.norm_apply_le_norm (by norm_num) (R.left n) i)
    (lp.norm_apply_le_norm (by norm_num) (R.right n) j) (norm_nonneg _) (norm_nonneg _)

theorem traceClass_scalar {I : Type} (c : ℂ) {X : Matrix I I ℂ} (hX : IsTraceClass X) : IsTraceClass (c • X) := by
  obtain ⟨R⟩ := hX
  refine ⟨⟨fun n => c • R.left n, R.right, ?_, ?_⟩⟩
  · simpa only [norm_smul, mul_assoc] using R.summable.mul_left ‖c‖
  · intro i j
    simp only [Matrix.smul_apply, smul_eq_mul, lp.coeFn_smul, Pi.smul_apply, R.coefficients, mul_assoc]
    rw [tsum_mul_left]

set_option maxHeartbeats 1400000 in
theorem traceClass_add {I : Type} {X Y : Matrix I I ℂ} (hX : IsTraceClass X) (hY : IsTraceClass Y) :
    IsTraceClass (X + Y) := by
  obtain ⟨R⟩ := hX
  obtain ⟨S⟩ := hY
  let e := Equiv.natSumNatEquivNat
  refine ⟨⟨fun n => Sum.elim R.left S.left (e.symm n), fun n => Sum.elim R.right S.right (e.symm n), ?_, ?_⟩⟩
  · let a : ℕ ⊕ ℕ → ℝ := fun n => ‖Sum.elim R.left S.left n‖ * ‖Sum.elim R.right S.right n‖
    have ha : Summable a := Summable.sum a R.summable S.summable
    change Summable (a ∘ e.symm)
    exact (e.symm.summable_iff).mpr ha
  · intro i j
    rw [← e.tsum_eq]
    simp only [Equiv.symm_apply_apply, Matrix.add_apply, R.coefficients, S.coefficients]
    let a : ℕ ⊕ ℕ → ℂ := fun n => Sum.elim R.left S.left n i * star (Sum.elim R.right S.right n j)
    have hR : Summable (a ∘ Sum.inl) := (coefficients_abs_summable R i j).of_norm
    have hS : Summable (a ∘ Sum.inr) := (coefficients_abs_summable S i j).of_norm
    exact (Summable.tsum_sum hR hS).symm

theorem traceClass_zero {I : Type} : IsTraceClass (0 : Matrix I I ℂ) := by
  refine ⟨⟨fun _ => 0, fun _ => 0, ?_, ?_⟩⟩ <;> simp

theorem traceClass_single {I : Type} [DecidableEq I] (u v : I) (a : ℂ) :
    IsTraceClass (Matrix.single u v a) := by
  let b : Hilbert I := lp.single 2 u a
  let c : Hilbert I := lp.single 2 v 1
  refine ⟨⟨fun n => if n = 0 then b else 0, fun n => if n = 0 then c else 0, ?_, ?_⟩⟩
  · apply summable_of_hasFiniteSupport
    apply Set.Finite.subset (Set.finite_singleton 0)
    intro n hn
    by_contra! h0
    have hn0 : n ≠ 0 := by simpa using h0
    exact hn (by simp [hn0])
  · intro i j
    rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
    by_cases hi : i = u
    · subst i
      by_cases hj : j = v
      · subst j
        simp [Matrix.single_apply, b, c]
      · simp [Matrix.single_apply, b, c, hj, Ne.symm hj]
    · by_cases hj : j = v
      · subst j
        simp [Matrix.single_apply, b, c, hi, Ne.symm hi]
      · simp [Matrix.single_apply, b, c, hi, Ne.symm hi, hj, Ne.symm hj]

theorem traceClass_sum {A I : Type} (s : Finset A) (M : A → Matrix I I ℂ)
    (h : ∀ a ∈ s, IsTraceClass (M a)) : IsTraceClass (∑ a ∈ s, M a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (traceClass_zero (I := I))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact traceClass_add (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

set_option maxHeartbeats 1400000 in
private theorem tensorVector_summable {I J : Type} (u : Hilbert I) (v : Hilbert J) :
    Summable (fun p : I × J => ‖u p.1 * v p.2‖ ^ (2 : ℝ≥0∞).toReal) := by
  simp_rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  have hU : Summable (fun i : I => ‖u i‖ ^ (2 : ℝ≥0∞).toReal) := (memℓp_gen_iff realTwo).mp u.property
  have hV : Summable (fun j : J => ‖v j‖ ^ (2 : ℝ≥0∞).toReal) := (memℓp_gen_iff realTwo).mp v.property
  exact hU.mul_of_nonneg hV
    (fun _ => Real.rpow_nonneg (norm_nonneg _) _) (fun _ => Real.rpow_nonneg (norm_nonneg _) _)

private def tensorVector {I J : Type} (u : Hilbert I) (v : Hilbert J) : Hilbert (I × J) :=
  ⟨fun p => u p.1 * v p.2, (memℓp_gen_iff realTwo).mpr (tensorVector_summable u v)⟩

private theorem norm_tensorVector_le {I J : Type} (u : Hilbert I) (v : Hilbert J) :
    ‖tensorVector u v‖ ≤ ‖u‖ * ‖v‖ := by
  apply lp.norm_le_of_tsum_le realTwo (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  change ∑' p : I × J, ‖u p.1 * v p.2‖ ^ (2 : ℝ≥0∞).toReal ≤ (‖u‖ * ‖v‖) ^ (2 : ℝ≥0∞).toReal
  simp_rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), lp.norm_rpow_eq_tsum realTwo]
  have hU := (memℓp_gen_iff realTwo).mp u.property
  have hV := (memℓp_gen_iff realTwo).mp v.property
  apply le_of_eq
  symm
  apply tsum_mul_tsum_of_summable_norm
  · simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hU
  · simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hV

/-- The coefficientwise tensor product of two trace-class matrices is trace class. -/
theorem traceClass_tensor {I J : Type} {X : Matrix I I ℂ} {Y : Matrix J J ℂ}
    (hX : IsTraceClass X) (hY : IsTraceClass Y) :
    IsTraceClass (QAlgorithms.Papers.Independent.Dependency50.P33.productCoeff X Y) := by
  obtain ⟨R⟩ := hX
  obtain ⟨S⟩ := hY
  let appL (n : ℕ × ℕ) := tensorVector (R.left n.1) (S.left n.2)
  let appR (n : ℕ × ℕ) := tensorVector (R.right n.1) (S.right n.2)
  refine ⟨⟨appL ∘ Nat.pairEquiv.symm, appR ∘ Nat.pairEquiv.symm,?_,?_⟩⟩
  · let a (n : ℕ × ℕ) := ‖appL n‖ * ‖appR n‖
    change Summable (a ∘ Nat.pairEquiv.symm)
    apply Nat.pairEquiv.symm.summable_iff.mpr
    have h := R.summable.mul_of_nonneg S.summable (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun n => ?_) h
    change ‖appL n‖ * ‖appR n‖ ≤ (‖R.left n.1‖ * ‖R.right n.1‖) * (‖S.left n.2‖ * ‖S.right n.2‖)
    calc
      _ ≤ (‖R.left n.1‖ * ‖S.left n.2‖) * (‖R.right n.1‖ * ‖S.right n.2‖) :=
        mul_le_mul (norm_tensorVector_le _ _) (norm_tensorVector_le _ _)
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  · intro i j
    rw [← Nat.pairEquiv.tsum_eq]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    change X i.1 j.1 * Y i.2 j.2 = _
    rw [R.coefficients, S.coefficients, tsum_mul_tsum_of_summable_norm
      (coefficients_abs_summable R i.1 j.1) (coefficients_abs_summable S i.2 j.2)]
    apply tsum_congr
    intro n
    simp [appL, appR, tensorVector]
    ring

private theorem amplify_comp {I J K A : Type} (T : Matrix I I ℂ → Matrix J J ℂ)
    (V : Matrix J J ℂ → Matrix K K ℂ) (X : Matrix (I × A) (I × A) ℂ) :
    tensorApply (V ∘ T) X = tensorApply V (tensorApply T X) := rfl

/-- The trace-class channel predicate is stable under composition. -/
theorem traceClassChannel_comp {I J K : Type} {T : Matrix I I ℂ → Matrix J J ℂ}
    {V : Matrix J J ℂ → Matrix K K ℂ} (hT : IsTraceClassChannel T) (hV : IsTraceClassChannel V) :
    IsTraceClassChannel (V ∘ T) := by
  refine ⟨fun X hX => hV.1 _ (hT.1 X hX), ?_, ?_, ?_⟩
  · intro X Y hx hy
    simp only [Function.comp_apply,hT.2.1 X Y hx hy,hV.2.1 _ _ (hT.1 _ hx) (hT.1 _ hy)]
  · intro c X hX
    simp only [Function.comp_apply,hT.2.2.1 c X hX,hV.2.2.1 c _ (hT.1 _ hX)]
  · intro n ρ
    rw [amplify_comp]
    exact hV.2.2.2 n ⟨_,hT.2.2.2 n ρ⟩

end GaussRepeaterNoGo.ChoiCodeReduction

open Matrix
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass tensorApply)

namespace GaussRepeaterNoGo.ChoiCodeReduction

noncomputable def recoverChoiCorner {A B : Type} [Fintype A] (w : A → ℝ)
    (J : Matrix (A × B) (A × B) ℂ) (X : Matrix A A ℂ) : Matrix B B ℂ :=
  fun i j => ∑ u, ∑ v, ((w u : ℂ) * (w v : ℂ))⁻¹ * X u v * J (u,i) (v,j)

/-- Finite input corners of a trace-class Choi operator produce trace-class outputs, even on an infinite basis. -/
theorem recoverChoiCorner_traceClass {A B : Type} [Fintype A] (w : A → ℝ)
    (J : Matrix (A × B) (A × B) ℂ) (hJ : IsTraceClass J) (X : Matrix A A ℂ) :
    IsTraceClass (recoverChoiCorner w J X) := by
  have he : recoverChoiCorner w J X =
      ∑ u : A, ∑ v : A, (((w u : ℂ) * (w v : ℂ))⁻¹ * X u v) •
        J.submatrix (fun i : B => (u,i)) (fun j : B => (v,j)) := by
    ext i j
    simp [recoverChoiCorner, Matrix.sum_apply]
  rw [he]
  apply traceClass_sum
  intro u hu
  apply traceClass_sum
  intro v hv
  apply traceClass_scalar
  exact traceClass_corner hJ _ _ (fun i j eq => congrArg Prod.snd eq) (fun i j eq => congrArg Prod.snd eq)

private theorem recoverChoi_pos_aux {A B C D : Type} [Fintype A] [Fintype D] (w : A → ℝ)
    (J : Matrix (A × B) (A × B) ℂ) (hJ : J.PosSemidef)
    (X : Matrix (A × C) (A × C) ℂ) (hX : X.PosSemidef) (l : D → B) (r : D → C) :
    Matrix.PosSemidef ((tensorApply (recoverChoiCorner w J) X).submatrix (fun i => (l i,r i)) (fun i => (l i,r i))) := by
  classical
  let Y : Matrix (A × D) (A × D) ℂ := fun a b => J (a.1,l a.2) (b.1,l b.2) * X (a.1,r a.2) (b.1,r b.2)
  have hY : Y.PosSemidef := by
    exact ((hJ.submatrix (fun a : A × D => (a.1,l a.2))).hadamard
      (hX.submatrix (fun a : A × D => (a.1,r a.2))))
  let P : Matrix D (A × D) ℂ := fun i a => if a.2 = i then (w a.1 : ℂ)⁻¹ else 0
  have hP := hY.mul_mul_conjTranspose_same P
  have hPY (i : D) (a : A × D) :
      (P * Y) i a = ∑ u : A, (w u : ℂ)⁻¹ * Y (u,i) a := by
    rw [Matrix.mul_apply]
    simp [P, Fintype.sum_prod_type, ite_mul, Finset.sum_ite_eq']
  have hPt (a : A × D) (j : D) :
      Pᴴ a j = if a.2 = j then (w a.1 : ℂ)⁻¹ else 0 := by
    rw [Matrix.conjTranspose_apply]
    by_cases h : a.2 = j <;> simp [P, h]
  let F : Matrix D D ℂ := (tensorApply (recoverChoiCorner w J) X).submatrix (fun i => (l i,r i)) (fun i => (l i,r i))
  change F.PosSemidef
  suffices he : F = P * Y * Pᴴ by rw [he]; exact hP
  ext i j
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, hPY, hPt, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_mul]
  dsimp [F, tensorApply, recoverChoiCorner]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  simp only [Y, _root_.mul_inv_rev]
  ring

/-- Complete positivity of finite-input weighted Choi reconstruction on arbitrary output and ancilla bases. -/
theorem recoverChoiCorner_cp {A B C : Type} [Fintype A] (w : A → ℝ)
    (J : Matrix (A × B) (A × B) ℂ) (hJ : J.PosSemidef)
    (X : Matrix (A × C) (A × C) ℂ) (hX : X.PosSemidef) :
    (tensorApply (recoverChoiCorner w J) X).PosSemidef := by
  classical
  let T := tensorApply (recoverChoiCorner w J) X
  have hsub (s : Finset (B × C)) : (T.submatrix (Subtype.val : s → B × C) Subtype.val).PosSemidef :=
    recoverChoi_pos_aux w J hJ X hX (fun i : s => i.val.1) (fun i : s => i.val.2)
  change T.PosSemidef
  refine ⟨?_,?_⟩
  · ext i j
    let s : Finset (B × C) := {i,j}
    have hi : i ∈ s := by simp [s]
    have hj : j ∈ s := by simp [s]
    exact (hsub s).isHermitian.apply ⟨i,hi⟩ ⟨j,hj⟩
  · intro x
    have h := (hsub x.support).dotProduct_mulVec_nonneg (fun i : x.support => x i)
    simpa [Finsupp.sum, ← Finset.sum_attach x.support, ← Finset.subtype_mem_eq_attach,
      ← Finsupp.subtypeDomain_apply, ← Finsupp.support_subtypeDomain, Matrix.mulVec, dotProduct,
      Finset.mul_sum, mul_assoc] using h

end GaussRepeaterNoGo.ChoiCodeReduction


open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)

namespace GaussRepeaterNoGo.ChoiCodeReduction

private theorem diagonal_norm_summable {I : Type} {M : Matrix I I ℂ} (hM : IsTraceClass M) :
    Summable (fun i => ‖M i i‖) := by
  obtain ⟨R⟩ := hM
  let g : ℕ × I → ℝ := fun z => ‖R.left z.1 z.2‖ * ‖R.right z.1 z.2‖
  have h₂ : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hprod : Summable g := by
    apply (summable_prod_of_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    refine ⟨fun n => lp.summable_mul h₂ (R.left n) (R.right n),?_⟩
    exact Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun n => lp.tsum_mul_le_mul_norm' h₂ (R.left n) (R.right n)) R.summable
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) hprod.prod_symm.prod
  rw [R.coefficients]
  simpa only [g, Function.comp_apply, Prod.swap_prod_mk, norm_mul, norm_star] using
    (norm_tsum_le_tsum_norm (coefficients_abs_summable R i i))

theorem diagonal_summable {I : Type} {M : Matrix I I ℂ} (hM : IsTraceClass M) :
    Summable (fun i => M i i) := (diagonal_norm_summable hM).of_norm

/-- The exact weighted input marginal of a trace-class Choi corner implies trace preservation. -/
theorem recoverChoiCorner_preserves_trace {A B : Type} [Fintype A] [DecidableEq A]
    (w : A → ℝ) (hw : ∀ u, w u ≠ 0) (J : Matrix (A × B) (A × B) ℂ) (hJ : IsTraceClass J)
    (htr : ∀ u v, ∑' j : B, J (u,j) (v,j) = if u = v then (w u : ℂ) * (w u : ℂ) else 0)
    (X : Matrix A A ℂ) : ∑' j : B, recoverChoiCorner w J X j j = ∑ u, X u u := by
  classical
  let Y (u v : A) (j : B) := ((w u : ℂ) * (w v : ℂ))⁻¹ * X u v * J (u,j) (v,j)
  have hs (u v : A) : Summable (Y u v) := (diagonal_summable
    (traceClass_corner hJ (fun i : B => (u,i)) (fun j : B => (v,j))
      (fun i j eq => congrArg Prod.snd eq) (fun i j eq => congrArg Prod.snd eq))).mul_left _
  have ht (u v : A) : ∑' j, Y u v j = if u = v then X u v else 0 := by
    dsimp [Y]
    rw [tsum_mul_left, htr]
    by_cases h : u = v
    · subst v
      have hw' : (w u : ℂ) ≠ 0 := by exact_mod_cast hw u
      have hn := mul_ne_zero hw' hw'
      rw [if_pos rfl, if_pos rfl, mul_right_comm, inv_mul_cancel₀ hn, one_mul]
    · simp [h]
  change (∑' j, ∑ u : A, ∑ v : A, Y u v j) = ∑ u, X u u
  have hS (u : A) (s : Finset A) : Summable (fun j => ∑ v ∈ s, Y u v j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert v s hv ih =>
      simp only [Finset.sum_insert hv]
      exact (hs u v).add ih
  rw [Summable.tsum_finsetSum (fun u _ => hS u Finset.univ)]
  apply Finset.sum_congr rfl
  intro u _
  rw [Summable.tsum_finsetSum (fun v _ => hs u v)]
  simp only [ht, Finset.sum_ite_eq, Finset.mem_univ, if_true]

end GaussRepeaterNoGo.ChoiCodeReduction


namespace GaussRepeaterNoGo.ChoiCodeReduction

private theorem complexQuad_posSemidef {I : Type} [Fintype I] (M : Matrix I I ℂ)
    (h : ∀ z, 0 ≤ star z ⬝ᵥ (M *ᵥ z)) : M.PosSemidef := by
  classical
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨?_,h⟩
  apply Matrix.isSymmetric_toEuclideanLin_iff.mp
  apply (LinearMap.isSymmetric_iff_inner_map_self_real _).mpr
  intro v
  have H : (inner ℂ v (M.toEuclideanLin v)).im = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanLin_apply]
    rw [dotProduct_comm]
    exact (RCLike.nonneg_iff.mp (h v.ofLp)).2
  have hc := Complex.conj_eq_iff_im.mpr H
  rw [← inner_conj_symm (M.toEuclideanLin v) v]
  simpa using hc.symm

private theorem finsetQuad_submatrix {I : Type} (M : Matrix I I ℂ) (s : Finset I)
    (v : s → ℂ) (z : I → ℂ) (hz : ∀ i : s, z i = v i) :
    star v ⬝ᵥ (M.submatrix (Subtype.val : s → I) Subtype.val *ᵥ v) =
      ∑ i ∈ s, ∑ j ∈ s, star (z i) * M i j * z j := by
  calc
    _ = ∑ i : s, ∑ j : s, star (z i) * M i j * z j := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.submatrix_apply, hz, Finset.mul_sum, mul_assoc]
    _ = ∑ i : s, ∑ j ∈ s, star (z i) * M i j * z j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_coe_sort s (fun j => star (z i) * M i j * z j)
    _ = _ := Finset.sum_coe_sort s (fun i => ∑ j ∈ s, star (z i) * M i j * z j)

theorem finite_quad_posSemidef {I : Type} {M : Matrix I I ℂ}
    (hM : ∀ (s : Finset I) (z : I → ℂ),
      (∑ i ∈ s, ∑ j ∈ s, star (z i) * M i j * z j).im = 0 ∧
      0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (z i) * M i j * z j).re) : M.PosSemidef := by
  classical
  have hsub (s : Finset I) : (M.submatrix (Subtype.val : s → I) Subtype.val).PosSemidef := by
    apply complexQuad_posSemidef
    intro v
    let z (i : I) := if h : i ∈ s then v ⟨i,h⟩ else 0
    rw [finsetQuad_submatrix M s v z (fun i => dif_pos i.property)]
    exact RCLike.nonneg_iff.mpr ⟨(hM s z).2,(hM s z).1⟩
  refine ⟨?_,?_⟩
  · ext i j
    let s : Finset I := {i,j}
    have hi : i ∈ s := by simp [s]
    have hj : j ∈ s := by simp [s]
    exact (hsub s).isHermitian.apply ⟨i,hi⟩ ⟨j,hj⟩
  · intro x
    have h := (hsub x.support).dotProduct_mulVec_nonneg (fun i : x.support => x i)
    simpa [Finsupp.sum, ← Finset.sum_attach x.support, ← Finset.subtype_mem_eq_attach,
      ← Finsupp.subtypeDomain_apply, ← Finsupp.support_subtypeDomain, Matrix.mulVec, dotProduct,
      Finset.mul_sum, mul_assoc] using h

theorem posSemidef_finite_quad {I : Type} {M : Matrix I I ℂ} (hM : M.PosSemidef)
    (s : Finset I) (z : I → ℂ) :
    (∑ i ∈ s, ∑ j ∈ s, star (z i) * M i j * z j).im = 0 ∧
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (z i) * M i j * z j).re := by
  have h := (hM.submatrix (Subtype.val : s → I)).dotProduct_mulVec_nonneg (fun i : s => z i)
  rwa [finsetQuad_submatrix M s _ z (fun _ => rfl), RCLike.nonneg_iff, and_comm] at h

private theorem recoverChoiCorner_amplified_traceClass {A B C : Type} [Fintype A]
    (w : A → ℝ) (J : Matrix (A × B) (A × B) ℂ) (hJ : IsTraceClass J)
    (X : Matrix (A × C) (A × C) ℂ) (hX : IsTraceClass X) :
    IsTraceClass (tensorApply (recoverChoiCorner w J) X) := by
  classical
  have hform : tensorApply (recoverChoiCorner w J) X =
      ∑ u : A, ∑ v : A, ((w u : ℂ) * (w v : ℂ))⁻¹ •
        QAlgorithms.Papers.Independent.Dependency50.P33.productCoeff
          (J.submatrix (fun i : B => (u,i)) (fun j : B => (v,j)))
          (X.submatrix (fun i : C => (u,i)) (fun j : C => (v,j))) := by
    ext i j
    simp only [tensorApply, recoverChoiCorner, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      QAlgorithms.Papers.Independent.Dependency50.P33.productCoeff, Matrix.submatrix_apply]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    ring
  rw [hform]
  apply traceClass_sum
  intro u _
  apply traceClass_sum
  intro v _
  apply traceClass_scalar
  exact traceClass_tensor ((traceClass_corner hJ (fun i : B => (u,i)) (fun j : B => (v,j))
    (fun i j eq => congrArg Prod.snd eq) (fun i j eq => congrArg Prod.snd eq)))
      (traceClass_corner hX (fun i : C => (u,i)) (fun j : C => (v,j))
        (fun i j eq => congrArg Prod.snd eq) (fun i j eq => congrArg Prod.snd eq))

end GaussRepeaterNoGo.ChoiCodeReduction

namespace GaussRepeaterNoGo.ChoiCodeReduction

private theorem trace_diag_fin_ancilla {B C : Type} [Fintype C] {M : Matrix (B × C) (B × C) ℂ}
    (hM : IsTraceClass M) : (∑' p : B × C, M p p) = ∑ c : C, ∑' b : B, M (b,c) (b,c) := by
  let e := Equiv.prodComm C B
  rw [← e.tsum_eq (fun p => M p p)]
  have hT : Summable (fun p : C × B => M (p.2,p.1) (p.2,p.1)) :=
    e.summable_iff.mpr (diagonal_summable hM)
  change (∑' p : C × B, M (p.2,p.1) (p.2,p.1)) = _
  rw [hT.tsum_prod, tsum_fintype]

theorem recoverChoiCorner_channel {A B : Type} [Fintype A] [DecidableEq A]
    (w : A → ℝ) (hw : ∀ u, w u ≠ 0) (J : Matrix (A × B) (A × B) ℂ)
    (hJ : IsTraceClass J) (hJp : J.PosSemidef)
    (htr : ∀ u v, ∑' j : B, J (u,j) (v,j) = if u = v then (w u : ℂ) * (w u : ℂ) else 0) :
    IsTraceClassChannel (recoverChoiCorner w J) := by
  refine ⟨fun X _ => recoverChoiCorner_traceClass w J hJ X, ?_,?_,?_⟩
  · intro X Y hx hy
    ext a b
    simp [recoverChoiCorner, mul_add, add_mul, Finset.sum_add_distrib]
  · intro c X hx
    ext a b
    simp only [recoverChoiCorner, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    ring
  · intro n ρ
    let X := ρ.coefficients
    let M := tensorApply (recoverChoiCorner w J) X
    have hX : IsDensity X := ρ.density
    have hM := recoverChoiCorner_amplified_traceClass w J hJ X hX.1
    have hMp : M.PosSemidef := recoverChoiCorner_cp w J hJp X (finite_quad_posSemidef hX.2.1)
    change IsDensity M
    refine ⟨hM, posSemidef_finite_quad hMp, Complex.reCLM.summable (diagonal_summable hM),?_⟩
    have hT : ∑' p, M p p = ∑' p, X p p := by
      rw [trace_diag_fin_ancilla hM, trace_diag_fin_ancilla hX.1]
      apply Finset.sum_congr rfl
      intro k hk
      exact (recoverChoiCorner_preserves_trace w hw J hJ htr (fun i j => X (i,k) (j,k))).trans
        (tsum_fintype _).symm
    change (∑' p, Complex.reCLM (M p p)) = 1
    rw [← Complex.reCLM.map_tsum (diagonal_summable hM), hT,
      Complex.reCLM.map_tsum (diagonal_summable hX.1)]
    exact hX.2.2.2

end GaussRepeaterNoGo.ChoiCodeReduction


namespace GaussRepeaterNoGo.ChoiCodeReduction

private theorem traceClassChannel_map_sum {I J K : Type} (s : Finset K) (X : K → Matrix I I ℂ)
    {T : Matrix I I ℂ → Matrix J J ℂ} (hT : IsTraceClassChannel T)
    (hX : ∀ k ∈ s, IsTraceClass (X k)) : T (∑ k ∈ s, X k) = ∑ k ∈ s, T (X k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa only [zero_smul] using hT.2.2.1 (0 : ℂ) (0 : Matrix I I ℂ) traceClass_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hT.2.1 _ _ (hX a (Finset.mem_insert_self _ _))
        (traceClass_sum s X (fun k hk => hX k (Finset.mem_insert_of_mem hk))),
      ih (fun k hk => hX k (Finset.mem_insert_of_mem hk))]

/-- A positive, nonzero diagonal weight does not lose any coefficients of a channel on a finite input basis. -/
theorem recoverChoiCorner_eq_channel {A B : Type} [Fintype A] [DecidableEq A]
    (w : A → ℝ) (hw : ∀ u, w u ≠ 0) (T : Matrix A A ℂ → Matrix B B ℂ)
    (hT : IsTraceClassChannel T) (X : Matrix A A ℂ) :
    recoverChoiCorner w
      (fun a b => (w a.1 : ℂ) * (w b.1 : ℂ) * T (Matrix.single a.1 b.1 1) a.2 b.2) X = T X := by
  classical
  let U (u v : A) := Matrix.single u v (1 : ℂ)
  have hX : X = ∑ u : A, ∑ v : A, X u v • U u v := by
    ext i j
    have hs (u : A) : (∑ v, if i = u ∧ j = v then X u v else 0) = if i = u then X u j else 0 := by
      by_cases h : i = u <;> simp [h, Finset.sum_ite_eq]
    simp [U, Matrix.sum_apply, Matrix.single_apply, hs, Finset.sum_ite_eq, Eq.comm]
  have hS (u v : A) : IsTraceClass (X u v • U u v) := traceClass_scalar _ (traceClass_single _ _ _)
  have hX' : T X = ∑ u : A, ∑ v : A, X u v • T (U u v) := by
    conv_lhs => rw [hX]
    rw [traceClassChannel_map_sum _ _ hT (fun u _ => traceClass_sum _ _ (fun v _ => hS u v))]
    apply Finset.sum_congr rfl
    intro u _
    rw [traceClassChannel_map_sum _ _ hT (fun v _ => hS u v)]
    apply Finset.sum_congr rfl
    intro v _
    exact hT.2.2.1 _ _ (traceClass_single _ _ _)
  rw [hX']
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, recoverChoiCorner]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  have hu : (w u : ℂ) ≠ 0 := by exact_mod_cast hw u
  have hv : (w v : ℂ) ≠ 0 := by exact_mod_cast hw v
  dsimp [U]
  have h := inv_mul_cancel₀ (mul_ne_zero hu hv)
  calc
    _ = (((w u : ℂ) * (w v : ℂ))⁻¹ * ((w u : ℂ) * (w v : ℂ))) *
        (X u v * T (Matrix.single u v 1) i j) := by ring
    _ = _ := by rw [h, one_mul]

end GaussRepeaterNoGo.ChoiCodeReduction

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsDensity tensorApply)

namespace GaussRepeaterNoGo.ChoiCodeReduction

noncomputable def realTrace {I : Type} (M : Matrix I I ℂ) : ℝ := ∑' i, (M i i).re

lemma sum_reDiag {I : Type} {M : Matrix I I ℂ} (h : IsTraceClass M) :
    Summable fun i => (M i i).re := Complex.reCLM.summable (diagonal_summable h)

lemma posOp_diag_nonneg {I : Type} {M : Matrix I I ℂ} (h : IsPosOp M) (i : I) : 0 ≤ (M i i).re :=
  (RCLike.nonneg_iff.mp (finite_quad_posSemidef h).diag_nonneg).1

lemma realTrace_nonneg {I : Type} {M : Matrix I I ℂ} (h : IsPosOp M) : 0 ≤ realTrace M :=
  tsum_nonneg (posOp_diag_nonneg h)

lemma entry_sq_le_diag {I : Type} {M : Matrix I I ℂ} (hP : IsPosOp M) (i j : I) :
    ‖M i j‖^2 ≤ (M i i).re * (M j j).re := by
  classical
  let e : Fin 2 → I := ![i,j]
  have hd := ((finite_quad_posSemidef hP).submatrix e).det_nonneg
  have hij : M j i = star (M i j) := ((finite_quad_posSemidef hP).isHermitian.apply j i).symm
  have hii : M i i = ((M i i).re : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa using (hP {i} (fun _ => 1)).1
  have hjj : M j j = ((M j j).re : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa using (hP {j} (fun _ => 1)).1
  rw [Matrix.det_fin_two] at hd
  change 0 ≤ M i i * M j j - M i j * M j i at hd
  rw [hij,hii,hjj,Complex.star_def,Complex.mul_conj, ← Complex.sq_norm,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub] at hd
  exact sub_nonneg.mp (RCLike.ofReal_nonneg.mp hd)
lemma entry_norm_le_realTrace {I : Type} {M : Matrix I I ℂ} (hM : IsTraceClass M) (hP : IsPosOp M) (i j : I) :
    ‖M i j‖ ≤ realTrace M := by
  have hsq := entry_sq_le_diag hP i j
  have hbound (k : I) : (M k k).re ≤ realTrace M := (sum_reDiag hM).le_tsum k (fun _ _ => posOp_diag_nonneg hP _)
  have hle : ‖M i j‖^2 ≤ (realTrace M)^2 := hsq.trans
    (by simpa [pow_two] using mul_le_mul (hbound i) (hbound j) (posOp_diag_nonneg hP j) (realTrace_nonneg hP))
  exact (sq_le_sq₀ (norm_nonneg _) (realTrace_nonneg hP)).mp hle

lemma posOp_add {I : Type} {M N : Matrix I I ℂ} (hM : IsPosOp M) (hN : IsPosOp N) : IsPosOp (M+N) :=
  posSemidef_finite_quad ((finite_quad_posSemidef hM).add (finite_quad_posSemidef hN))

lemma realTrace_add {I : Type} {M N : Matrix I I ℂ} (hM : IsTraceClass M) (hN : IsTraceClass N) :
    realTrace (M+N) = realTrace M + realTrace N := by
  simp only [realTrace, Matrix.add_apply, Complex.add_re, (sum_reDiag hM).tsum_add (sum_reDiag hN)]

lemma realTrace_real_smul {I : Type} (r : ℝ) (M : Matrix I I ℂ) :
    realTrace ((r : ℂ) • M) = r * realTrace M := by
  simp only [realTrace, Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, tsum_mul_left]

lemma realTrace_mono {I : Type} {M N : Matrix I I ℂ} (hM : IsTraceClass M) (hN : IsTraceClass N)
    (hMN : IsPosOp (N - M)) : realTrace M ≤ realTrace N := by
  apply (sum_reDiag hM).tsum_le_tsum _ (sum_reDiag hN)
  intro i
  have := posOp_diag_nonneg hMN i
  simpa [sub_nonneg] using this

lemma zero_of_positive_trace_zero {I : Type} {M : Matrix I I ℂ} (hM : IsTraceClass M)
    (hP : IsPosOp M) (h0 : realTrace M = 0) : M = 0 := by
  ext i j
  exact norm_le_zero_iff.mp (by simpa [h0] using entry_norm_le_realTrace hM hP i j)

private def unitAncilla (I : Type) : I × Fin 1 ≃ I where
  toFun := Prod.fst
  invFun := fun i => (i,0)
  left_inv := fun ⟨_i,j⟩ => Prod.ext rfl (Subsingleton.elim 0 j)
  right_inv := fun _ => rfl

lemma ae_instrument_positive {Ω I J : Type} [MeasureSpace Ω]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} {M : Matrix I I ℂ} (hT : IsInstrument T)
    (hM : IsTraceClass M) (hP : IsPosOp M) : ∀ᵐ x, IsPosOp (T x M) := by
  let e := unitAncilla I
  let f := unitAncilla J
  let A := M.submatrix e e
  have hA := traceClass_corner hM e e e.injective e.injective
  have hAp : IsPosOp A := posSemidef_finite_quad ((finite_quad_posSemidef hP).submatrix e)
  filter_upwards [hT.completelyPositive 1 A hA hAp] with x hx
  exact posSemidef_finite_quad ((finite_quad_posSemidef hx).submatrix f.symm)

lemma posOp_real_smul {I : Type} (r : ℝ) (hr : 0 ≤ r) {M : Matrix I I ℂ} (hM : IsPosOp M) :
    IsPosOp ((r : ℂ) • M) := by
  intro s z
  have he : (∑ i ∈ s, ∑ j ∈ s, star (z i) * ((r : ℂ) • M) i j * z j) =
      (r : ℂ) * (∑ i ∈ s, ∑ j ∈ s, star (z i) * M i j * z j) := by
    simp only [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  rw [he,Complex.im_ofReal_mul,Complex.re_ofReal_mul,(hM s z).1,mul_zero]
  exact ⟨rfl, mul_nonneg hr (hM s z).2⟩

/-- A positive trace-class input has integrated output trace equal to its original trace. -/
theorem instrument_integrated_pos_trace {Ω I J : Type} [MeasureSpace Ω] [Countable J]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T)
    {M : Matrix I I ℂ} (hM : IsTraceClass M) (hP : IsPosOp M) :
    (∫⁻ x, ENNReal.ofReal (realTrace (T x M))) = ENNReal.ofReal (realTrace M) := by
  let p := realTrace M
  rcases (realTrace_nonneg hP).eq_or_lt with hp | hp
  · have hM0 := zero_of_positive_trace_zero hM hP hp.symm
    have he := hT.map_smul 0 (0 : Matrix I I ℂ) traceClass_zero
    rw [hM0]
    have hr : (fun x => ENNReal.ofReal (realTrace (T x 0))) =ᵐ[volume] 0 := by
      filter_upwards [he] with x hx
      have hxx : T x 0 = 0 := by simpa using hx
      simp [hxx,realTrace]
    rw [lintegral_congr_ae hr]
    simp [realTrace]
  · let X := ((p⁻¹ : ℝ) : ℂ) • M
    have hXtr := traceClass_scalar ((p⁻¹ : ℝ) : ℂ) hM
    have hXp : IsPosOp X := posOp_real_smul p⁻¹ (inv_nonneg.mpr hp.le) hP
    have hXd : IsDensity X := ⟨hXtr,hXp,sum_reDiag hXtr,by
      change realTrace X = 1
      rw [realTrace_real_smul, inv_mul_cancel₀ hp.ne']⟩
    have hMrep : (p : ℂ) • X = M := by
      dsimp [X]
      rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
    rw [← hMrep]
    have hmeas : Measurable (fun x => ENNReal.ofReal (realTrace (T x X))) := by
      apply Measurable.ennreal_ofReal
      exact Measurable.tsum (fun i => Complex.continuous_re.measurable.comp (hT.measurable X hXtr i i))
    have he : (fun x => ENNReal.ofReal (realTrace (T x ((p : ℂ) • X)))) =ᵐ[volume]
        fun x => ENNReal.ofReal p * ENNReal.ofReal (realTrace (T x X)) := by
      filter_upwards [hT.map_smul (p : ℂ) X hXtr] with x hx
      rw [hx, realTrace_real_smul, ENNReal.ofReal_mul hp.le]
    have hN : (∫⁻ x, ENNReal.ofReal (realTrace (T x X))) = 1 := hT.normalized X hXd
    rw [lintegral_congr_ae he, lintegral_const_mul _ hmeas, hN, mul_one, hMrep]

end GaussRepeaterNoGo.ChoiCodeReduction

namespace GaussRepeaterNoGo.ChoiCodeReduction
private noncomputable def numberBasis (I : Type) : HilbertBasis I ℂ (Hilbert I) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)


end GaussRepeaterNoGo.ChoiCodeReduction

open Matrix Filter
open scoped ENNReal ComplexOrder
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass NuclearExpansion)

namespace GaussRepeaterNoGo.ChoiCodeReduction

private theorem lpTwo_real_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

private theorem sqrt_diag_sq {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M) (i : I) :
    (Real.sqrt ((M i i).re))^2 = (M i i).re := Real.sq_sqrt (posOp_diag_nonneg hp i)

private noncomputable def sqrtDiagVector {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M)
    (hs : Summable (fun i => (M i i).re)) : Hilbert I := by
  refine ⟨fun i => ((Real.sqrt (M i i).re : ℝ) : ℂ), (memℓp_gen_iff lpTwo_real_pos).mpr ?_⟩
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    ENNReal.toReal_ofNat, Real.rpow_two, sqrt_diag_sq hp] using hs

private theorem diagVector_bound {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M)
    (hs : Summable (fun i => (M i i).re)) (i j : I) :
    ‖M i j‖ ≤ ‖sqrtDiagVector hp hs i‖ * ‖sqrtDiagVector hp hs j‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow]
  change ‖M i j‖^2 ≤ ‖(Real.sqrt (M i i).re : ℂ)‖^2 * ‖(Real.sqrt (M j j).re : ℂ)‖^2
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),sqrt_diag_sq hp] using entry_sq_le_diag hp i j

private theorem lpTwo_holder : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
  simpa only [ENNReal.toReal_ofNat] using Real.HolderConjugate.two_two

private theorem psdRow_summable {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M)
    (hs : Summable (fun i => (M i i).re)) (u : Hilbert I) (i : I) :
    Summable fun j => ‖M i j * u j‖ := by
  let w := sqrtDiagVector hp hs
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) ((lp.summable_mul lpTwo_holder w u).mul_left ‖w i‖)
  rw [norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (diagVector_bound hp hs i j) (norm_nonneg _)

private theorem psdRow_bound {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M)
    (hs : Summable (fun i => (M i i).re)) (u : Hilbert I) (i : I) :
    ‖∑' j, M i j * u j‖ ≤ ‖sqrtDiagVector hp hs i‖ * (‖sqrtDiagVector hp hs‖ * ‖u‖) := by
  let w := sqrtDiagVector hp hs
  refine (norm_tsum_le_tsum_norm (psdRow_summable hp hs u i)).trans ?_
  calc
    _ ≤ ∑' j, ‖w i‖ * (‖w j‖ * ‖u j‖) := (psdRow_summable hp hs u i).tsum_le_tsum
      (fun j => by rw [norm_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (diagVector_bound hp hs i j) (norm_nonneg _))
      ((lp.summable_mul lpTwo_holder w u).mul_left _)
    _ ≤ _ := by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (lp.tsum_mul_le_mul_norm' lpTwo_holder w u) (norm_nonneg _)

private noncomputable def psdKernelApply {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M)
    (hs : Summable (fun i => (M i i).re)) (u : Hilbert I) : Hilbert I := by
  let w := sqrtDiagVector hp hs
  let b := ‖w‖ * ‖u‖
  refine ⟨fun i => ∑' j, M i j * u j, (memℓp_gen_iff lpTwo_real_pos).mpr ?_⟩
  have hsum := (memℓp_gen_iff lpTwo_real_pos).mp w.property
  simp only [ENNReal.toReal_ofNat,Real.rpow_two] at hsum ⊢
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_) (hsum.mul_right (b^2))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (psdRow_bound hp hs u i) 2

private theorem psdKernelApply_norm {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M)
    (hs : Summable (fun i => (M i i).re)) (u : Hilbert I) :
    ‖psdKernelApply hp hs u‖ ≤ ‖sqrtDiagVector hp hs‖ ^ 2 * ‖u‖ := by
  let w := sqrtDiagVector hp hs
  let b := ‖w‖ * ‖u‖
  have hb : 0 ≤ b := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [pow_two,mul_assoc]
  change ‖psdKernelApply hp hs u‖ ≤ ‖w‖ * b
  apply lp.norm_le_of_tsum_le lpTwo_real_pos (mul_nonneg (norm_nonneg _) hb)
  rw [Real.mul_rpow (norm_nonneg _) hb, lp.norm_rpow_eq_tsum lpTwo_real_pos w, ← tsum_mul_right]
  have h1 := (memℓp_gen_iff lpTwo_real_pos).mp (psdKernelApply hp hs u).property
  have h2 := ((memℓp_gen_iff lpTwo_real_pos).mp w.property).mul_right (b ^ (2 : ℝ≥0∞).toReal)
  simp only [ENNReal.toReal_ofNat,Real.rpow_two] at h1 h2 ⊢
  refine h1.tsum_le_tsum (fun i => ?_) h2
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (psdRow_bound hp hs u i) 2

private noncomputable def psdKernelOperator {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M)
    (hs : Summable (fun i => (M i i).re)) : Hilbert I →L[ℂ] Hilbert I :=
  (show Hilbert I →ₗ[ℂ] Hilbert I from {
    toFun := psdKernelApply hp hs
    map_add' := by
      intro u v
      apply Subtype.ext
      funext i
      change (∑' j, M i j * (u j + v j)) = (∑' j, M i j * u j) + ∑' j, M i j * v j
      simp_rw [mul_add]
      exact (psdRow_summable hp hs u i).of_norm.tsum_add (psdRow_summable hp hs v i).of_norm
    map_smul' := by
      intro c u
      apply Subtype.ext
      funext i
      change (∑' j, M i j * (c * u j)) = c * ∑' j, M i j * u j
      rw [← tsum_mul_left]
      exact tsum_congr fun j => by ring }).mkContinuous _ (psdKernelApply_norm hp hs)

private theorem psdKernelOperator_basis {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M)
    (hs : Summable (fun i => (M i i).re)) (i j : I) : psdKernelOperator hp hs (numberBasis I j) i = M i j := by
  classical
  change (∑' k, M i k * (numberBasis I j) k) = _
  have h (k : I) : (numberBasis I j) k = if k = j then 1 else 0 := by
    rw [← (numberBasis I).repr_symm_single j]
    change lp.single (E := fun _ : I => ℂ) 2 j (1 : ℂ) k = _
    simp [lp.single_apply,Pi.single_apply]
  rw [tsum_eq_single j]
  · simp [h]
  · intro k hk
    simp [h,hk]

private theorem psdKernelOperator_positive {I : Type} {M : Matrix I I ℂ} (hp : IsPosOp M)
    (hs : Summable (fun i => (M i i).re)) : (psdKernelOperator hp hs).IsPositive := by
  classical
  let A := psdKernelOperator hp hs
  let b := numberBasis I
  have hEntry (i j : I) : inner ℂ (b i) (A (b j)) = M i j := by
    rw [← b.repr_symm_single i]
    change inner ℂ (lp.single (E := fun _ : I => ℂ) 2 i 1) (A (b j)) = _
    rw [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]
    exact psdKernelOperator_basis hp hs i j
  have hnonneg (u : Hilbert I) : 0 ≤ inner ℂ u (A u) := by
    let S := {z : ℂ | 0 ≤ z}
    have hclosed : IsClosed S := by
      change IsClosed {z : ℂ | 0 ≤ z}
      have he : {z : ℂ | 0 ≤ z} = {z : ℂ | 0 ≤ z.re} ∩ {z : ℂ | z.im = 0} := by
        ext z
        change 0 ≤ z ↔ 0 ≤ z.re ∧ z.im = 0
        exact RCLike.nonneg_iff
      rw [he]
      exact (isClosed_le continuous_const Complex.continuous_re).inter (isClosed_eq Complex.continuous_im continuous_const)
    have ht := b.hasSum_repr u
    apply hclosed.mem_of_tendsto ((by fun_prop : Continuous fun y : Hilbert I => inner ℂ y (A y)).continuousAt.tendsto.comp ht)
    apply Filter.Eventually.of_forall
    intro s
    change 0 ≤ inner ℂ (∑ i ∈ s, b.repr u i • b i) (A (∑ i ∈ s, b.repr u i • b i))
    have he : inner ℂ (∑ i ∈ s, b.repr u i • b i) (A (∑ i ∈ s, b.repr u i • b i)) =
        ∑ i ∈ s, ∑ j ∈ s, star (b.repr u i) * M i j * b.repr u j := by
      rw [map_sum,sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul,inner_smul_left,inner_smul_right,hEntry]
      change star (b.repr u i) * (b.repr u j * M i j) = _
      ring
    rw [he]
    exact RCLike.nonneg_iff.mpr ⟨(hp s (b.repr u)).2,(hp s (b.repr u)).1⟩
  apply (ContinuousLinearMap.isPositive_toLinearMap_iff A).mp
  apply (LinearMap.isPositive_iff_complex A.toLinearMap).mpr
  intro u
  have h := hnonneg u
  have he : star (inner ℂ u (A u)) = inner ℂ (A u) u := inner_conj_symm _ _
  obtain ⟨h₁',h₂'⟩ := RCLike.nonneg_iff.mp h
  have h' : 0 ≤ inner ℂ (A u) u := by
    rw [← he]
    apply RCLike.nonneg_iff.mpr
    refine ⟨h₁',?_⟩
    change (star (inner ℂ u (A u))).im = 0
    rw [Complex.star_def, Complex.conj_im]
    exact neg_eq_zero.mpr h₂'
  obtain ⟨h₁,h₂⟩ := RCLike.nonneg_iff.mp h'
  exact ⟨Complex.ext rfl h₂.symm,h₁⟩

private theorem positive_operator_square_root {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (hA : A.IsPositive) :
    ∃ B : H →L[ℂ] H, IsSelfAdjoint B ∧ B * B = A := by
  obtain ⟨B,hB,_,hBB⟩ :=
    CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts hA.isSelfAdjoint hA.spectrumRestricts
  exact ⟨B,hB,hBB⟩

set_option maxHeartbeats 350000 in
/-- A positive number-basis kernel with finite diagonal mass is nuclear. The positive
square root of its bounded operator gives a summable rank-one expansion. -/
theorem positive_gram_expansion {I : Type} [Countable I] {M : Matrix I I ℂ}
    (hp : IsPosOp M) (hs : Summable (fun i => (M i i).re)) :
    ∃ f : ℕ → Hilbert I, Summable (fun k => ‖f k‖ * ‖f k‖) ∧
      (∑' k, ‖f k‖ * ‖f k‖) = realTrace M ∧
      (∀ i j, M i j = ∑' k, f k i * star (f k j)) := by
  classical
  letI : Encodable I := Encodable.ofCountable I
  let A := psdKernelOperator hp hs
  let b := numberBasis I
  have hA : A.IsPositive := psdKernelOperator_positive hp hs
  obtain ⟨B,hB,hBB⟩ := positive_operator_square_root A hA
  have hBs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hB

  have hcoord (x : Hilbert I) (i : I) : inner ℂ (b i) x = x i := (b.repr_apply_apply x i).symm
  let v (i : I) := B (b i)
  have hsymm (x y : Hilbert I) : inner ℂ (B x) y = inner ℂ x (B y) := hBs x y
  have hG (i j : I) : inner ℂ (v i) (v j) = M i j := calc
    _ = inner ℂ (b i) (B (B (b j))) := hsymm (b i) (B (b j))
    _ = inner ℂ (b i) (A (b j)) := congrArg (fun Q : Hilbert I →L[ℂ] Hilbert I =>
      inner ℂ (b i) (Q (b j))) hBB
    _ = A (b j) i := hcoord _ _
    _ = _ := psdKernelOperator_basis hp hs i j
  have hG' (i j : I) : HasSum (fun k => v k i * star (v k j)) (M i j) := by
    rw [← hG]
    refine (b.hasSum_inner_mul_inner (v i) (v j)).congr_fun fun k => ?_
    have h₁ : inner ℂ (v i) (b k) = v k i :=
      (hsymm (b i) (b k)).trans (hcoord _ _)
    have h₂ : inner ℂ (b k) (v j) = star (v k j) :=
      ((hsymm (b k) (b j)).symm.trans (inner_conj_symm _ _).symm).trans
        (congrArg star (hcoord _ _))
    exact (congrArg₂ (· * ·) h₁ h₂).symm
  have hv (i : I) : ‖v i‖ * ‖v i‖ = (M i i).re := by
    have hi : inner ℂ (v i) (v i) = ((‖v i‖ : ℝ) : ℂ)^2 := inner_self_eq_norm_sq_to_K _
    have he := congrArg Complex.re (hi.symm.trans (hG i i))
    simpa only [pow_two,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] using he
  let f : ℕ → Hilbert I := Function.extend Encodable.encode v 0
  have hf (i : I) : f (Encodable.encode i) = v i := Function.Injective.extend_apply Encodable.encode_injective _ _ _
  have hzero (k : ℕ) (hk : k ∉ Set.range (Encodable.encode (α := I))) : f k = 0 :=
    Function.extend_apply' _ _ _ hk
  have hsum : HasSum (fun k => ‖f k‖ * ‖f k‖) (realTrace M) := by
    have he (k : ℕ) (hk : k ∉ Set.range (Encodable.encode (α := I))) : ‖f k‖ * ‖f k‖ = 0 := by
      rw [hzero k hk,norm_zero,zero_mul]
    apply (Encodable.encode_injective.hasSum_iff he).mp
    refine hs.hasSum.congr_fun fun i => ?_
    change ‖f (Encodable.encode i)‖ * ‖f (Encodable.encode i)‖ = (M i i).re
    exact (congrArg (fun u : Hilbert I => ‖u‖ * ‖u‖) (hf i)).trans (hv i)
  refine ⟨f,hsum.summable,hsum.tsum_eq,fun i j => ?_⟩
  have hzero' (k : ℕ) (hk : k ∉ Set.range (Encodable.encode (α := I))) : f k i * star (f k j) = 0 := by
    simp [hzero k hk]
  have hsum' : HasSum (fun k => f k i * star (f k j)) (M i j) := by
    apply (Encodable.encode_injective.hasSum_iff hzero').mp
    refine (hG' i j).congr_fun fun k => ?_
    change f (Encodable.encode k) i * star (f (Encodable.encode k) j) = v k i * star (v k j)
    exact congrArg (fun u : Hilbert I => u i * star (u j)) (hf k)
  exact hsum'.tsum_eq.symm

theorem traceClass_of_positive_summable_diag {I : Type} [Countable I] {M : Matrix I I ℂ}
    (hp : IsPosOp M) (hs : Summable (fun i => (M i i).re)) : IsTraceClass M := by
  obtain ⟨f,hf,_,he⟩ := positive_gram_expansion hp hs
  exact ⟨⟨f,f,hf,he⟩⟩

end GaussRepeaterNoGo.ChoiCodeReduction

open Matrix
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel tensorApply)

namespace GaussRepeaterNoGo.ChoiCodeReduction

private theorem density_reindex {I J : Type} {X : Matrix I I ℂ} (hX : IsDensity X)
    (e : J ≃ I) : IsDensity (X.submatrix e e) := by
  refine ⟨traceClass_corner hX.1 e e e.injective e.injective,
    posSemidef_finite_quad ((finite_quad_posSemidef hX.2.1).submatrix e),?_,?_⟩
  · exact e.summable_iff.mpr hX.2.2.1
  · change (∑' j, (X (e j) (e j)).re) = 1
    rw [e.tsum_eq (fun i => (X i i).re)]
    exact hX.2.2.2

private def prodFinOne (I : Type) : I × Fin 1 ≃ I where
  toFun := Prod.fst
  invFun := fun i => (i,0)
  left_inv := fun ⟨i,j⟩ => Prod.ext rfl (Subsingleton.elim 0 j)
  right_inv := fun _ => rfl

/-- The channel sends every density operator to a density operator. -/
theorem traceClassChannel_map_density {I J : Type} {T : Matrix I I ℂ → Matrix J J ℂ}
    (hT : IsTraceClassChannel T) {X : Matrix I I ℂ} (hX : IsDensity X) : IsDensity (T X) := by
  let Y := X.submatrix (prodFinOne I) (prodFinOne I)
  have hY : IsDensity Y := density_reindex hX (prodFinOne I)
  have h := hT.2.2.2 1 ⟨Y,hY⟩
  have h' := density_reindex h (prodFinOne J).symm
  exact h'

end GaussRepeaterNoGo.ChoiCodeReduction

open Matrix
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33
  (IsTraceClass IsTraceClassChannel IsDensity State tensorApply)

namespace GaussRepeaterNoGo.ChoiCodeReduction

theorem finite_matrix_traceClass {I : Type} [Fintype I] (X : Matrix I I ℂ) :
    IsTraceClass X := by
  classical
  rw [show X = ∑ i, ∑ j, Matrix.single i j (X i j) from by
    ext a b
    simp only [Matrix.sum_apply,Matrix.single_apply]
    have he (i : I) :
        (∑ j, if i = a ∧ j = b then X i j else 0) = if i = a then X i b else 0 := by
      by_cases hi : i = a <;> simp [hi,Finset.sum_ite_eq']
    simp_rw [he]
    simp [apply_ite,Finset.sum_ite_eq']]
  exact traceClass_sum _ _ (fun i _ => traceClass_sum _ _ (fun j _ => traceClass_single i j _))

private def bellEntries (d : ℕ) (p : Fin d × Fin d) : ℂ := if p.1 = p.2 then 1 else 0

private noncomputable def bellMatrix (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (((d : ℝ)⁻¹ : ℝ) : ℂ) • vecMulVec (bellEntries d) (star (bellEntries d))

private theorem bellMatrix_slice (d : ℕ) (i j : Fin d) :
    (show Matrix (Fin d) (Fin d) ℂ from fun u v => bellMatrix d (u,i) (v,j)) =
      (((d : ℝ)⁻¹ : ℝ) : ℂ) • Matrix.single i j 1 := by
  ext u v
  change bellMatrix d (u,i) (v,j) = (((d : ℝ)⁻¹ : ℝ) : ℂ) * Matrix.single i j 1 u v
  by_cases hu : u = i <;> by_cases hv : v = j <;>
    simp [bellMatrix,bellEntries,Matrix.smul_apply,Matrix.vecMulVec_apply,Matrix.single_apply,hu,hv] <;>
      first | (intro h; exact (hu h.symm).elim) | (intro h; exact (hv h.symm).elim)

private theorem bellMatrix_density (d : ℕ) (hd : 0 < d) : IsDensity (bellMatrix d) := by
  have hPSD : (bellMatrix d).PosSemidef :=
    (Matrix.posSemidef_vecMulVec_self_star (bellEntries d)).smul
      (RCLike.ofReal_nonneg.mpr (inv_nonneg.mpr (Nat.cast_nonneg _)))
  refine ⟨finite_matrix_traceClass _,posSemidef_finite_quad hPSD,sum_reDiag (finite_matrix_traceClass _),?_⟩
  have hdiag (i j : Fin d) : (bellMatrix d (i,j) (i,j)).re = if i = j then (d : ℝ)⁻¹ else 0 := by
    by_cases h : i = j <;>
      simp [bellMatrix,bellEntries,Matrix.smul_apply,Matrix.vecMulVec_apply,h]
  rw [tsum_fintype,Fintype.sum_prod_type]
  simp_rw [hdiag]
  simp [Finset.sum_ite_eq', Finset.sum_const, nsmul_eq_mul, ne_of_gt (Nat.cast_pos.mpr hd : (0:ℝ) < d)]

/-- The unnormalized finite-input Choi kernel of a channel is positive
trace class. This includes an infinite output basis. -/
theorem traceClassChannel_choi {d : ℕ} (hd : 0 < d) {B : Type}
    {T : Matrix (Fin d) (Fin d) ℂ → Matrix B B ℂ} (hT : IsTraceClassChannel T) :
    IsTraceClass (fun p q : Fin d × B => T (Matrix.single p.1 q.1 1) p.2 q.2) ∧
    IsPosOp (fun p q : Fin d × B => T (Matrix.single p.1 q.1 1) p.2 q.2) := by
  let ρ : State (Fin d × Fin d) := ⟨bellMatrix d,bellMatrix_density d hd⟩
  let e : Fin d × B ≃ B × Fin d := Equiv.prodComm _ _
  let M := (tensorApply T ρ.coefficients).submatrix e e
  have ht := hT.2.2.2 d ρ
  have hm : IsTraceClass M := traceClass_corner ht.1 _ _ e.injective e.injective
  have hp : IsPosOp M := posSemidef_finite_quad ((finite_quad_posSemidef ht.2.1).submatrix e)
  have he : ((d : ℝ) : ℂ) • M = (fun p q : Fin d × B => T (Matrix.single p.1 q.1 1) p.2 q.2) := by
    ext ⟨i,b⟩ ⟨j,c⟩
    change ((d : ℝ) : ℂ) * T (fun u v => bellMatrix d (u,i) (v,j)) b c = _
    have hmap := hT.2.2.1 (((d : ℝ)⁻¹ : ℝ) : ℂ) (Matrix.single i j 1) (traceClass_single i j 1)
    have hentry := congrFun (congrFun ((congrArg T (bellMatrix_slice d i j)).trans hmap) b) c
    rw [hentry]
    change ((d : ℝ) : ℂ) * ((((d : ℝ)⁻¹ : ℝ) : ℂ) * T (Matrix.single i j 1) b c) = _
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd.ne'), Complex.ofReal_one, one_mul]
  exact he ▸ ⟨traceClass_scalar _ hm, posOp_real_smul _ (Nat.cast_nonneg _) hp⟩

/-- A diagonal matrix unit is a density. -/
theorem single_one_density {I : Type} [Fintype I] [DecidableEq I] (i : I) :
    IsDensity (Matrix.single i i (1 : ℂ)) := by
  have he : Matrix.single i i (1 : ℂ) = diagonal (fun j => if j = i then 1 else 0) := by
    ext a b
    by_cases ha : a = i <;> by_cases hb : b = i <;>
      simp_all [Matrix.single_apply,Matrix.diagonal_apply,eq_comm]
  refine ⟨traceClass_single _ _ _, ?_, sum_reDiag (traceClass_single _ _ _), ?_⟩
  · rw [he]
    exact posSemidef_finite_quad (PosSemidef.diagonal (fun j => by split <;> simp))
  · rw [he,tsum_fintype]
    simp [apply_ite,Finset.sum_ite_eq']

theorem traceClassChannel_diag_unit_le_one {I B : Type} [Fintype I] [DecidableEq I]
    (T : Matrix I I ℂ → Matrix B B ℂ) (hT : IsTraceClassChannel T) (i : I) (b : B) :
    (T (Matrix.single i i 1) b b).re ≤ 1 := by
  have h := traceClassChannel_map_density hT (single_one_density i)
  rw [← h.2.2.2]
  exact h.2.2.1.le_tsum b (fun j _ => posOp_diag_nonneg h.2.1 j)

end GaussRepeaterNoGo.ChoiCodeReduction

open Matrix
open scoped ENNReal ComplexOrder
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass)

namespace GaussRepeaterNoGo.ChoiCodeReduction

/-- Selected entries of a positive Choi kernel admit Gram vectors in a common
countable environment. A diagonal entry at most one gives a contraction vector. -/
theorem choi_gram_vectors {I B : Type} [Countable I] [Countable B]
    (J : Matrix (I × B) (I × B) ℂ) (hJ : IsTraceClass J) (hp : IsPosOp J)
    (b : I → B) (hdiag : ∀ i, (J (i,b i) (i,b i)).re ≤ 1) :
    ∃ a : I → Hilbert ℕ, (∀ i, ‖a i‖ ≤ 1) ∧
      ∀ i j, inner ℂ (a i) (a j) = J (i,b i) (j,b j) := by
  obtain ⟨f,hf,_,hcoeff⟩ := positive_gram_expansion hp (sum_reDiag hJ)
  have hTwo : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have sh (i : I) : Summable (fun k => ‖star (f k (i,b i))‖ ^ (2 : ℝ≥0∞).toReal) := by
    refine Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (norm_nonneg _) _) (fun k => ?_) hf
    rw [norm_star, ENNReal.toReal_ofNat,Real.rpow_two,pow_two]
    have h := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (f k) (i,b i)
    exact mul_le_mul h h (norm_nonneg _) (norm_nonneg _)
  let a (i : I) : Hilbert ℕ := ⟨fun k => star (f k (i,b i)), (memℓp_gen_iff hTwo).mpr (sh i)⟩
  have hGram (i j : I) : inner ℂ (a i) (a j) = J (i,b i) (j,b j) := by
    rw [lp.inner_eq_tsum,hcoeff]
    refine tsum_congr fun k => ?_
    rw [RCLike.inner_apply]
    change star (f k (j,b j)) * star (star (f k (i,b i))) = _
    rw [star_star,mul_comm]
  refine ⟨a,fun i => ?_,hGram⟩
  have hi : inner ℂ (a i) (a i) = ((‖a i‖ : ℝ) : ℂ)^2 := inner_self_eq_norm_sq_to_K _
  have he := congrArg Complex.re (hi.symm.trans (hGram i i))
  have hsq : ‖a i‖^2 = (J (i,b i) (i,b i)).re := by
    simpa only [pow_two,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] using he
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by rw [hsq,one_pow]; exact hdiag i)

/-- Entanglement fidelity after a diagonal positive filter is the squared norm
of the weighted Bell-overlap vector. -/
theorem entFidelity_diagonal_filter_eq_overlap {d : ℕ}
    (Λ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ)
    (a : Fin d → Hilbert ℕ)
    (hGram : ∀ i j, inner ℂ (a i) (a j) = Λ (Matrix.single i j 1) i j)
    (hLin : ∀ (c : ℂ) i j, Λ (c • (Matrix.single i j (1 : ℂ))) = c • Λ (Matrix.single i j 1))
    (r : Fin d → ℝ) :
    entFidelity (fun X => Λ (fun i j => (r i : ℂ) * (r j : ℂ) * X i j)) =
      (‖∑ i, r i • a i‖ / (d : ℝ)) ^ 2 := by
  classical
  have he (i j : Fin d) :
      (show Matrix (Fin d) (Fin d) ℂ from fun u v => (r u : ℂ) * (r v : ℂ) * Matrix.single i j 1 u v) =
        ((r i : ℂ) * (r j : ℂ)) • Matrix.single i j 1 := by
    ext u v
    change (r u : ℂ) * (r v : ℂ) * Matrix.single i j 1 u v =
      ((r i : ℂ) * (r j : ℂ)) * Matrix.single i j 1 u v
    by_cases h : i = u ∧ j = v
    · rcases h with ⟨rfl,rfl⟩
      simp [Matrix.single_apply,Matrix.smul_apply]
    · simp [Matrix.single_apply,Matrix.smul_apply,h]
  have hF : (∑ i : Fin d, ∑ j : Fin d,
      (((r i : ℂ) * (r j : ℂ)) * Λ (Matrix.single i j 1) i j).re) = ‖∑ i, r i • a i‖^2 := by
    have h : inner ℂ (∑ i, r i • a i) (∑ i, r i • a i) =
        ∑ i : Fin d, ∑ j : Fin d, ((r i : ℂ) * (r j : ℂ)) * Λ (Matrix.single i j 1) i j := by
      rw [sum_inner]
      simp only [inner_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [RCLike.real_smul_eq_coe_smul (K := ℂ),inner_smul_left,inner_smul_right,
        RCLike.conj_ofReal, hGram]
      let z : ℂ := Λ (Matrix.single i j 1) i j
      change (r j : ℂ) * ((r i : ℂ) * z) = ((r i : ℂ) * (r j : ℂ)) * z
      rw [← mul_assoc]
      exact congrArg (fun x : ℂ => x * z) (mul_comm _ _)
    have hn : inner ℂ (∑ i, r i • a i) (∑ i, r i • a i) =
        ((‖∑ i, r i • a i‖ : ℝ) : ℂ)^2 := inner_self_eq_norm_sq_to_K _
    have hh := congrArg Complex.re (hn.symm.trans h)
    simpa only [Complex.re_sum,pow_two,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] using hh.symm
  have hex (i j : Fin d) :
      Λ (fun u v => (r u : ℂ) * (r v : ℂ) * Matrix.single i j 1 u v) i j =
        ((r i : ℂ) * (r j : ℂ)) * Λ (Matrix.single i j 1) i j := by
    exact congrFun (congrFun ((congrArg Λ (he i j)).trans (hLin _ i j)) i) j
  unfold entFidelity
  simp_rw [hex]
  rw [hF,div_pow]

end GaussRepeaterNoGo.ChoiCodeReduction

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsDensity State tensorApply productCoeff)

namespace GaussRepeaterNoGo.ChoiCodeReduction

private def ancillaCorner {I A : Type} (M : Matrix (I × A) (I × A) ℂ) (a b : A) : Matrix I I ℂ :=
  M.submatrix (fun i => (i,a)) (fun j => (j,b))

private theorem traceClass_ancillaCorner {I A : Type} {M : Matrix (I × A) (I × A) ℂ}
    (hM : IsTraceClass M) (a b : A) : IsTraceClass (ancillaCorner M a b) :=
  traceClass_corner hM _ _ (fun _ _ h => congrArg Prod.fst h) (fun _ _ h => congrArg Prod.fst h)

private theorem traceClass_ancilla_operator {I J A : Type} [Fintype A]
    (T : Matrix I I ℂ → Matrix J J ℂ) (M : Matrix (I × A) (I × A) ℂ)
    (h : ∀ a b, IsTraceClass (T (ancillaCorner M a b))) : IsTraceClass (tensorApply T M) := by
  classical
  have eq : tensorApply T M = ∑ a : A, ∑ b : A, productCoeff (T (ancillaCorner M a b)) (Matrix.single a b 1) := by
    ext ⟨i,c⟩ ⟨j,d⟩
    simp only [Matrix.sum_apply, productCoeff, Matrix.single_apply]
    have hsum (a : A) : (∑ b : A, T (ancillaCorner M a b) i j * (if a = c ∧ b = d then (1 : ℂ) else 0)) =
        if a = c then T (ancillaCorner M a d) i j else 0 := by
      by_cases ha : a = c <;> simp [ha, Finset.sum_ite_eq', Finset.sum_ite_eq]
    simp_rw [hsum]
    simp [Finset.sum_ite_eq', tensorApply,ancillaCorner, Matrix.submatrix_apply]
    rfl
  rw [eq]
  exact traceClass_sum _ _ (fun a _ => traceClass_sum _ _ (fun b _ =>
    traceClass_tensor (h a b) (traceClass_single a b 1)))

private theorem realTrace_fintype_ancilla {I A : Type} [Fintype A]
    {M : Matrix (I × A) (I × A) ℂ} (hM : IsTraceClass M) :
    realTrace M = ∑ a : A, realTrace (ancillaCorner M a a) := by
  let e := Equiv.prodComm A I
  unfold realTrace
  rw [← e.tsum_eq (fun k => (M k k).re)]
  have hs : Summable (fun p : A × I => (M (p.2,p.1) (p.2,p.1)).re) := e.summable_iff.mpr (sum_reDiag hM)
  change (∑' p : A × I, (M (p.2,p.1) (p.2,p.1)).re) = _
  rw [hs.tsum_prod,tsum_fintype]
  rfl

private theorem realTrace_finSum {A I : Type} (s : Finset A) (M : A → Matrix I I ℂ)
    (hM : ∀ i ∈ s, IsTraceClass (M i)) : realTrace (∑ i ∈ s, M i) = ∑ i ∈ s, realTrace (M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [realTrace]
  | @insert a s ha ih =>
    have hs (j : A) (hj : j ∈ s) := hM j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, realTrace_add (hM a (Finset.mem_insert_self a s))
      (traceClass_sum s M hs), ih hs]

private theorem ae_map_finite_sum {Ω I J B : Type} [MeasureSpace Ω] {T : Ω → Matrix I I ℂ → Matrix J J ℂ}
    (hT : IsInstrument T) (s : Finset B) (M : B → Matrix I I ℂ) (hM : ∀ b ∈ s, IsTraceClass (M b)) :
    ∀ᵐ x, T x (∑ b ∈ s, M b) = ∑ b ∈ s, T x (M b) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [hT.map_smul 0 (0 : Matrix I I ℂ) traceClass_zero] with x hx
    simpa using hx
  | @insert b s hb ih =>
    have hs (j : B) (hj : j ∈ s) := hM j (Finset.mem_insert_of_mem hj)
    filter_upwards [hT.map_add (M b) (∑ j ∈ s, M j) (hM b (Finset.mem_insert_self b s)) (traceClass_sum s M hs), ih hs] with x h₁ h₂
    simp [Finset.sum_insert hb,h₁,h₂]

private theorem density_ancilla_marginal {I A : Type} [Fintype A] (ρ : State (I × A)) :
    IsDensity (∑ a : A, ancillaCorner ρ.coefficients a a) := by
  have hs (a : A) := traceClass_ancillaCorner ρ.density.1 a a
  have htc := traceClass_sum Finset.univ _ (fun a _ => hs a)
  have hpos (a : A) : (ancillaCorner ρ.coefficients a a).PosSemidef :=
    (finite_quad_posSemidef ρ.density.2.1).submatrix _
  exact ⟨htc, posSemidef_finite_quad (Matrix.posSemidef_sum _ (fun a _ => hpos a)), sum_reDiag htc, by
    change realTrace (∑ a : A, ancillaCorner ρ.coefficients a a) = 1
    rw [realTrace_finSum _ _ (fun a _ => hs a), ← realTrace_fintype_ancilla ρ.density.1]
    exact ρ.density.2.2.2⟩

private theorem ae_amplified_traceClass {Ω I J A : Type} [MeasureSpace Ω] [Fintype A]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T) {X : Matrix (I × A) (I × A) ℂ}
    (hX : IsTraceClass X) : ∀ᵐ ω, IsTraceClass (tensorApply (T ω) X) := by
  have ht (a b : A) := hT.traceClass (ancillaCorner X a b) (traceClass_ancillaCorner hX a b)
  filter_upwards [ae_all_iff.mpr fun a => ae_all_iff.mpr (ht a)] with x hx
  exact traceClass_ancilla_operator _ X hx

private theorem ae_amplified_positive {Ω I J A : Type} [MeasureSpace Ω] [Fintype A]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T) (n : ℕ)
    (M : Matrix ((I × A) × Fin n) ((I × A) × Fin n) ℂ) (hM : IsTraceClass M) (hMp : IsPosOp M) :
    ∀ᵐ x, IsPosOp (tensorApply (tensorApply (T x) (A := A)) M) := by
  let q := Fintype.equivFin (A × Fin n)
  let g (K : Type) : (K × A) × Fin n ≃ K × Fin (Fintype.card (A × Fin n)) :=
    (Equiv.prodAssoc K A (Fin n)).trans (Equiv.prodCongr (Equiv.refl K) q)
  let S := M.submatrix (g I).symm (g I).symm
  have hs := traceClass_corner hM (g I).symm (g I).symm (g I).symm.injective (g I).symm.injective
  have hp := posSemidef_finite_quad ((finite_quad_posSemidef hMp).submatrix (g I).symm)
  filter_upwards [hT.completelyPositive _ S hs hp] with x hx
  have h := posSemidef_finite_quad ((finite_quad_posSemidef hx).submatrix (g J))
  have he : tensorApply (tensorApply (T x)) M = (tensorApply (T x) S).submatrix (g J) (g J) := by
    ext ⟨⟨i,a⟩,c⟩ ⟨⟨j,b⟩,d⟩
    change T x (fun u v => M ((u,a),c) ((v,b),d)) i j =
      T x (fun u v => M ((u,(q.symm (q (a,c))).1),(q.symm (q (a,c))).2)
        ((v,(q.symm (q (b,d))).1),(q.symm (q (b,d))).2)) i j
    simp
  rwa [he]

/-- Finite ancillary systems preserve the complete positivity, trace-class values and
normalization of an instrument with a measured classical record. -/
theorem instrument_finite_amplification {Ω I J A : Type} [MeasureSpace Ω] [Fintype A]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T) :
    IsInstrument (fun x => tensorApply (T x) (A := A)) := by
  refine ⟨?_,fun _ hX => ae_amplified_traceClass hT hX,?_,?_,ae_amplified_positive hT,?_⟩
  · intro X hX i j
    exact hT.measurable _ (traceClass_ancillaCorner hX i.2 j.2) i.1 j.1
  · intro X Y hX hY
    have h (a b : A) := hT.map_add _ _ (traceClass_ancillaCorner hX a b) (traceClass_ancillaCorner hY a b)
    filter_upwards [ae_all_iff.mpr fun a => ae_all_iff.mpr (h a)] with x hx
    ext ⟨i,a⟩ ⟨j,b⟩
    exact congrFun (congrFun (hx a b) i) j
  · intro c X hX
    have h (a b : A) := hT.map_smul c _ (traceClass_ancillaCorner hX a b)
    filter_upwards [ae_all_iff.mpr fun a => ae_all_iff.mpr (h a)] with x hx
    ext ⟨i,a⟩ ⟨j,b⟩
    exact congrFun (congrFun (hx a b) i) j
  · intro X hX
    let ρ : State (I × A) := ⟨X,hX⟩
    let Y := ∑ a : A, ancillaCorner X a a
    have hY : IsDensity Y := density_ancilla_marginal ρ
    have hx (a : A) := hT.traceClass (ancillaCorner X a a) (traceClass_ancillaCorner hX.1 a a)
    have he : ∀ᵐ x, realTrace (tensorApply (T x) X) = realTrace (T x Y) := by
      filter_upwards [ae_amplified_traceClass hT hX.1, ae_all_iff.mpr hx,
        ae_map_finite_sum hT Finset.univ (fun a => ancillaCorner X a a)
          (fun a _ => traceClass_ancillaCorner hX.1 a a)] with x h₁ h₂ h₃
      rw [realTrace_fintype_ancilla h₁, show T x Y = ∑ a, T x (ancillaCorner X a a) from h₃,
        realTrace_finSum _ _ (fun a _ => h₂ a)]
      rfl
    change (∫⁻ x, ENNReal.ofReal (realTrace (tensorApply (T x) X))) = 1
    refine (lintegral_congr_ae ?_).trans (hT.normalized Y hY)
    filter_upwards [he] with x hx
    exact congrArg ENNReal.ofReal hx

end GaussRepeaterNoGo.ChoiCodeReduction

open MeasureTheory Set
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClassChannel tensorApply)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel)

namespace GaussRepeaterNoGo.ChoiCodeReduction

private theorem recordless_volume_univ (n : ℕ) :
    (volume : Measure (Fin n → Fin 0 → ℝ)) Set.univ = 1 := by
  have he : Set.pi (Set.univ : Set (Fin n)) (fun _ => (Set.univ : Set (Fin 0 → ℝ))) =
      (Set.univ : Set (Fin n → Fin 0 → ℝ)) := by ext x; simp
  rw [← he,volume_pi_pi]
  have h0 : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
    rw [volume_pi,Measure.pi_empty_univ]
  simp only [h0,Finset.prod_const_one]

private theorem recordless_eq_zero {n : ℕ} (x : Fin n → Fin 0 → ℝ) : x = 0 := by
  funext i j
  exact Fin.elim0 j

private theorem ae_recordless_iff {n : ℕ} {p : (Fin n → Fin 0 → ℝ) → Prop} :
    (∀ᵐ x ∂volume, p x) ↔ p 0 := by
  classical
  constructor
  · intro h
    by_contra hn
    rw [ae_iff] at h
    have he : {x | ¬p x} = Set.univ := by
      ext x
      rw [recordless_eq_zero x]
      simp [hn]
    rw [he,recordless_volume_univ] at h
    exact one_ne_zero h
  · intro h
    exact Filter.Eventually.of_forall (fun x => by simpa only [recordless_eq_zero x] using h)

 /-- An instrument with no classical record is a trace-preserving channel. -/
theorem recordless_instrument_is_channel {I J : Type} {m : ℕ}
    {Q : (Fin m → Fin 0 → ℝ) → Matrix I I ℂ → Matrix J J ℂ}
    (hQ : IsInstrument Q) : IsTraceClassChannel (Q 0) := by
  refine ⟨fun X hX => ae_recordless_iff.mp (hQ.traceClass X hX),
    fun X Y hX hY => ae_recordless_iff.mp (hQ.map_add X Y hX hY),
    fun c X hX => ae_recordless_iff.mp (hQ.map_smul c X hX),?_⟩
  intro k ρ
  let X := ρ.coefficients
  have hQk := instrument_finite_amplification (A := Fin k) hQ
  have htr := ae_recordless_iff.mp (hQk.traceClass X ρ.density.1)
  have hpos := ae_recordless_iff.mp (ae_instrument_positive hQk ρ.density.1 ρ.density.2.1)
  refine ⟨htr,hpos,sum_reDiag htr,?_⟩
  have hn := hQk.normalized X ρ.density
  have hconst :
      (fun x => ENNReal.ofReal (realTrace (tensorApply (Q x) X))) =
        fun _ : Fin m → Fin 0 → ℝ => ENNReal.ofReal (realTrace (tensorApply (Q 0) X)) := by
    funext x
    rw [recordless_eq_zero x]
  change (∫⁻ x, ENNReal.ofReal (realTrace (tensorApply (Q x) X))) = 1 at hn
  rw [hconst,lintegral_const,recordless_volume_univ,mul_one] at hn
  exact ENNReal.ofReal_eq_one.mp hn

/-- On a block with no classical record, an encoder and decoder with the
target entanglement fidelity give a code for the original channel. -/
theorem recordless_code_of_fidelity {N n d : ℕ} {ε : ℝ}
    (A : OscillatorKernel (Fin N) → OscillatorKernel (Fin N))
    (Q : (Fin n → Fin 0 → ℝ) → OscillatorKernel (Fin n × Fin N) → OscillatorKernel (Fin n × Fin N))
    (hQ : IsTensorPowerInstr (fun _ : Fin 0 → ℝ => A) n Q)
    (E : Matrix (Fin d) (Fin d) ℂ → OscillatorKernel (Fin n × Fin N))
    (D : OscillatorKernel (Fin n × Fin N) → Matrix (Fin d) (Fin d) ℂ)
    (hE : IsTraceClassChannel E) (hD : IsTraceClassChannel D)
    (hF : 1 - ε ≤ entFidelity (fun X => D (Q 0 (E X)))) :
    IsCode (fun _ : Fin 0 → ℝ => A) n d ε := by
  letI : IsProbabilityMeasure (volume : Measure (Fin n → Fin 0 → ℝ)) := ⟨recordless_volume_univ n⟩
  have hz (x : Fin n → Fin 0 → ℝ) : x = 0 := by
    funext i j
    exact Fin.elim0 j
  have h :
      (fun x : Fin n → Fin 0 → ℝ => entFidelity (fun X => D (Q x (E X)))) =
        fun _ => entFidelity (fun X => D (Q 0 (E X))) := by
    funext x
    rw [hz x]
  refine ⟨E,Q,fun _ => D,hE,hQ,fun _ => hD,?_⟩
  rw [h]
  exact ⟨integrable_const _, by simpa only [integral_const,probReal_univ,one_smul] using hF⟩

end GaussRepeaterNoGo.ChoiCodeReduction

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)

namespace GaussRepeaterNoGo.ChoiCodeReduction

/-- The trace profile of a density under an instrument is a normalized
Lebesgue-integrable probability density. -/
theorem instrument_trace_probability {Ω I J : Type} [MeasureSpace Ω] [Countable J]
    {T : Ω → Matrix I I ℂ → Matrix J J ℂ} (hT : IsInstrument T)
    {X : Matrix I I ℂ} (hX : IsDensity X) :
    Integrable (fun x => realTrace (T x X)) ∧ (∫ x, realTrace (T x X)) = 1 := by
  let p (x : Ω) := realTrace (T x X)
  have hmeas : Measurable p := Measurable.tsum
    (fun i => Complex.continuous_re.measurable.comp (hT.measurable X hX.1 i i))
  have hn : (∫⁻ x, ENNReal.ofReal (p x)) = 1 := hT.normalized X hX
  have hp : 0 ≤ᵐ[volume] p := (ae_instrument_positive hT hX.1 hX.2.1).mono fun _ hx => realTrace_nonneg hx
  have hi : Integrable p := by
    refine ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hp).mpr ?_⟩
    rw [hn]
    exact ENNReal.one_lt_top
  refine ⟨hi,?_⟩
  exact ENNReal.ofReal_eq_one.mp ((ofReal_integral_eq_lintegral_ofReal hi hp).trans hn)

/-- The maximally mixed input used to measure the probability of a
postselected code branch. -/
noncomputable def logicalMixed (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  (((d : ℝ)⁻¹ : ℝ) : ℂ) • 1

theorem logicalMixed_density {d : ℕ} (hd : 0 < d) : IsDensity (logicalMixed d) := by
  have htc : QAlgorithms.Papers.Independent.Dependency50.P33.IsTraceClass (logicalMixed d) :=
    finite_matrix_traceClass _
  have hn : 0 ≤ ((d : ℝ)⁻¹ : ℝ) := inv_nonneg.mpr (Nat.cast_nonneg _)
  refine ⟨htc,posOp_real_smul _ hn (posSemidef_finite_quad PosSemidef.one),
    sum_reDiag htc,?_⟩
  change realTrace (logicalMixed d) = 1
  rw [logicalMixed,realTrace_real_smul]
  simp [realTrace,tsum_fintype,Finset.sum_const,nsmul_eq_mul,ne_of_gt (Nat.cast_pos.mpr hd : (0:ℝ) < d)]

theorem instrument_logical_probability {Ω J K : Type} [MeasureSpace Ω] [Countable K] {d : ℕ} (hd : 0 < d)
    (E : Matrix (Fin d) (Fin d) ℂ → Matrix J J ℂ) (hE : IsTraceClassChannel E)
    {T : Ω → Matrix J J ℂ → Matrix K K ℂ} (hT : IsInstrument T) :
    Integrable (fun x => realTrace (T x (E (logicalMixed d)))) ∧
      (∫ x, realTrace (T x (E (logicalMixed d)))) = 1 :=
  instrument_trace_probability hT (traceClassChannel_map_density hE (logicalMixed_density hd))

end GaussRepeaterNoGo.ChoiCodeReduction

open MeasureTheory Matrix
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClassChannel)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel)

namespace GaussRepeaterNoGo.ChoiCodeReduction

/-- A logical channel supplies the overlap vectors for every diagonal encoder
filter on the same logical basis. -/
theorem logical_channel_overlap {d : ℕ} (hd : 0 < d)
    (Λ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ) (hΛ : IsTraceClassChannel Λ) :
    ∃ a : Fin d → Hilbert ℕ, (∀ i, ‖a i‖ ≤ 1) ∧
      (∀ w : Fin d → ℝ, entFidelity (fun X => Λ (fun i j => (w i : ℂ) * (w j : ℂ) * X i j)) =
        (‖∑ i, w i • a i‖ / (d : ℝ)) ^ 2) ∧
      entFidelity Λ = (‖∑ i, a i‖ / (d : ℝ)) ^ 2 := by
  obtain ⟨hJ,hJp⟩ := traceClassChannel_choi hd hΛ
  obtain ⟨a,ha,hGram⟩ := choi_gram_vectors _ hJ hJp id (fun i =>
    traceClassChannel_diag_unit_le_one Λ hΛ i i)
  have hw (w : Fin d → ℝ) := entFidelity_diagonal_filter_eq_overlap Λ a hGram
    (fun c i j => hΛ.2.2.1 _ _ (traceClass_single i j 1)) w
  exact ⟨a,ha,hw,by simpa only [Complex.ofReal_one,one_mul,one_smul] using hw (fun _ => 1)⟩

/-- The record-by-record factorization supplies the normalized filter witnesses
used by the capacity comparison. Probability and fidelity profiles come from
the original code, so choosing the channels requires no measurable selection. -/
theorem record_filter_witnesses_of_logical_channels {N L n d : ℕ}
    {Ω : Type} [MeasureSpace Ω]
    (S : (Fin L → ℝ) → OscillatorKernel (Fin N) → OscillatorKernel (Fin N))
    (hd : 0 < d) (p f : Ω → ℝ)
    (hP : Integrable p) (hF : Integrable f) (hp1 : ∫ x, p x = 1)
    (hBr : ∀ᵐ x, ∃ (w : Fin d → ℝ)
        (Λ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ),
      IsTraceClassChannel Λ ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, (w i)^2) = p x * (d : ℝ) ∧
      f x = entFidelity (fun X => Λ (fun i j => (w i : ℂ) * (w j : ℂ) * X i j)) ∧
      (∀ ε > 0, 1 - ε ≤ entFidelity Λ → IsCode S n d ε)) :
    ∃ (p' : Ω → ℝ) (a : Ω → Fin d → Hilbert ℕ) (h : Ω → Fin d → ℝ),
      p' =ᵐ[volume] p ∧ Integrable p' ∧ (∫ x, p' x) = 1 ∧
      (∀ᵐ x, 0 ≤ p' x ∧ (p' x = 0 → f x ≤ 0)) ∧
      (∀ᵐ x, (∀ i, ‖a x i‖ ≤ 1) ∧ (∀ i, 0 ≤ h x i) ∧ (∑ i, (h x i)^2 = (d : ℝ)) ∧
        f x ≤ p' x * (‖∑ i, h x i • a x i‖ / (d : ℝ))^2) ∧
      (∀ x, 0 < p' x → ∀ ε > 0,
        (1 - ε) * (d : ℝ)^2 ≤ ‖∑ i, a x i‖^2 → IsCode S n d ε) := by
  classical
  let Good (x : Ω) : Prop :=
    ∃ (a : Fin d → Hilbert ℕ) (h : Fin d → ℝ),
      0 ≤ p x ∧ (p x = 0 → f x ≤ 0) ∧
      (∀ i, ‖a i‖ ≤ 1) ∧ (∀ i, 0 ≤ h i) ∧ (∑ i, (h i)^2 = (d : ℝ)) ∧
      f x ≤ p x * (‖∑ i, h i • a i‖ / (d : ℝ))^2 ∧
      (0 < p x → ∀ ε > 0, (1 - ε) * (d : ℝ)^2 ≤ ‖∑ i, a i‖^2 → IsCode S n d ε)
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hgood : ∀ᵐ x, Good x := by
    filter_upwards [hBr] with x hx
    obtain ⟨w,Λ,hΛ,hw,hs,hf,hCode⟩ := hx
    obtain ⟨a,ha,hWeighted,hUnweighted⟩ := logical_channel_overlap hd Λ hΛ
    have hs0 : 0 ≤ ∑ i, (w i)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hp : 0 ≤ p x := by nlinarith only [hs,hs0,hd']
    have hZero (hz : p x = 0) : f x = 0 := by
      have he : ∀ i, w i = 0 := by
        intro i
        have hi : (w i)^2 ≤ ∑ j, (w j)^2 :=
          Finset.single_le_sum (f := fun j => (w j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        rw [hs,hz,zero_mul] at hi
        nlinarith
      rw [hf,hWeighted]
      simp [he]
    rcases hp.eq_or_lt with hz | hpos
    · have hz' := hz.symm
      refine ⟨a,fun _ => 1,hp,fun h => (hZero h).le,ha,by simp,by simp,?_,?_⟩
      · simp [hz',hZero hz']
      · simp [hz']
    · let r := Real.sqrt (p x)
      have hr : 0 < r := Real.sqrt_pos.2 hpos
      have hr2 : r^2 = p x := Real.sq_sqrt hpos.le
      let h (i : Fin d) := w i / r
      have hhs : ∑ i, (h i)^2 = (d : ℝ) := by
        simp only [h,div_pow]
        rw [← Finset.sum_div,hs,hr2,mul_comm, mul_div_cancel_right₀ _ hpos.ne']
      have he : (∑ i, w i • a i) = r • ∑ i, h i • a i := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [smul_smul]
        congr 1
        exact (mul_div_cancel₀ (w i) hr.ne').symm
      refine ⟨a,h,hp,fun h => (hZero h).le,ha,fun i => div_nonneg (hw i) hr.le,hhs,?_,?_⟩
      · rw [hf,hWeighted,he,norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_div_assoc,mul_pow,hr2]
      · intro _ ε hε hTarget
        apply hCode ε hε
        rw [hUnweighted,div_pow]
        exact (le_div_iff₀ (sq_pos_of_pos hd')).mpr hTarget
  let p' (x : Ω) := if Good x then p x else 0
  let a (x : Ω) : Fin d → Hilbert ℕ := if h : Good x then h.choose else fun _ => 0
  let w (x : Ω) : Fin d → ℝ := if h : Good x then h.choose_spec.choose else fun _ => 1
  have hp' : p' =ᵐ[volume] p := hgood.mono fun x hx => if_pos hx
  refine ⟨p',a,w,hp',hP.congr hp'.symm,(integral_congr_ae hp').trans hp1,?_,?_,?_⟩
  · filter_upwards [hgood] with x hx
    simpa [p',hx] using ⟨hx.choose_spec.choose_spec.1,hx.choose_spec.choose_spec.2.1⟩
  · filter_upwards [hgood] with x hx
    have h := hx.choose_spec.choose_spec.2.2
    simpa only [a,w,p',hx,if_pos,dif_pos] using ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
  · intro x h ε hε he
    have hx : Good x := by
      by_contra hn
      simp [p',hn] at h
    have hh := hx.choose_spec.choose_spec.2.2.2.2.2.2
    apply hh (by simpa [p',hx] using h) ε hε
    have ha₀ : a x = hx.choose := dif_pos hx
    rw [← ha₀]
    exact he

end GaussRepeaterNoGo.ChoiCodeReduction

open MeasureTheory Matrix
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClassChannel)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel)

namespace GaussRepeaterNoGo.ChoiCodeReduction

/-- A block code admits pointwise pure-loss reconstructions with a diagonal
logical filter. The contexts that depend on the record may be chosen separately
at each record. -/
def BlockLogicalFactorization {N K : ℕ}
    (R : (Fin K → ℝ) → OscillatorKernel (Fin N) → OscillatorKernel (Fin N))
    (A : OscillatorKernel (Fin N) → OscillatorKernel (Fin N)) : Prop :=
  ∀ n d, 0 < d →
    ∀ (E : Matrix (Fin d) (Fin d) ℂ → OscillatorKernel (Fin n × Fin N))
      (P : (Fin n → Fin K → ℝ) →
        OscillatorKernel (Fin n × Fin N) → OscillatorKernel (Fin n × Fin N))
      (D : (Fin n → Fin K → ℝ) →
        OscillatorKernel (Fin n × Fin N) → Matrix (Fin d) (Fin d) ℂ),
      IsTraceClassChannel E → IsTensorPowerInstr R n P → (∀ x, IsTraceClassChannel (D x)) →
      ∃ Q : (Fin n → Fin 0 → ℝ) →
          OscillatorKernel (Fin n × Fin N) → OscillatorKernel (Fin n × Fin N),
        IsTensorPowerInstr (fun _ : Fin 0 → ℝ => A) n Q ∧
        (∀ᵐ x, ∃ (w : Fin d → ℝ)
            (F : Matrix (Fin d) (Fin d) ℂ → OscillatorKernel (Fin n × Fin N))
            (G : OscillatorKernel (Fin n × Fin N) → Matrix (Fin d) (Fin d) ℂ),
          IsTraceClassChannel F ∧ IsTraceClassChannel G ∧ (∀ i, 0 ≤ w i) ∧
          (∑ i, (w i)^2) = (∑' b, (P x (E ((((d : ℝ)⁻¹ : ℝ) : ℂ) • 1)) b b).re) * (d : ℝ) ∧
          entFidelity (fun X => D x (P x (E X))) =
            entFidelity (fun X => G (Q 0 (F (fun i j => (w i : ℂ) * (w j : ℂ) * X i j)))))

/-- Pointwise block reconstructions imply the exact witnesses consumed by the
forward-record capacity bound. -/
theorem block_record_filter_reduction {N K : ℕ}
    (R : (Fin K → ℝ) → OscillatorKernel (Fin N) → OscillatorKernel (Fin N))
    (A : OscillatorKernel (Fin N) → OscillatorKernel (Fin N))
    (hSim : BlockLogicalFactorization R A) :
    ∀ n d δ, 0 < d → 0 < δ → δ < 1 → IsCode R n d δ →
      ∃ (p f : (Fin n → Fin K → ℝ) → ℝ)
        (a : (Fin n → Fin K → ℝ) → Fin d → Hilbert ℕ) (h : (Fin n → Fin K → ℝ) → Fin d → ℝ),
        Integrable p ∧ Integrable f ∧ (∫ x, p x) = 1 ∧ 1 - δ ≤ ∫ x, f x ∧
        (∀ᵐ x, 0 ≤ p x ∧ (p x = 0 → f x ≤ 0)) ∧
        (∀ᵐ x, (∀ i, ‖a x i‖ ≤ 1) ∧ (∀ i, 0 ≤ h x i) ∧ (∑ i, (h x i)^2 = (d : ℝ)) ∧
          f x ≤ p x * (‖∑ i, h x i • a x i‖ / d)^2) ∧
        (∀ x, 0 < p x → ∀ ε > 0, (1 - ε) * (d : ℝ)^2 ≤ ‖∑ i, a x i‖^2 → IsCode (fun _ : Fin 0 → ℝ => A) n d ε) := by
  intro n d δ hd _ _ hCode
  obtain ⟨E,P,D,hE,hP,hD,hf,hfAvg⟩ := hCode
  let p (x : Fin n → Fin K → ℝ) := realTrace (P x (E (logicalMixed d)))
  let f (x : Fin n → Fin K → ℝ) := entFidelity (fun X => D x (P x (E X)))
  obtain ⟨hp,hp1⟩ := instrument_logical_probability hd E hE hP.1
  obtain ⟨Q,hQ,hFac⟩ := hSim n d hd E P D hE hP hD
  have hQC := recordless_instrument_is_channel hQ.1
  have hBr : ∀ᵐ x, ∃ (w : Fin d → ℝ)
        (Λ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ),
      IsTraceClassChannel Λ ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, (w i)^2) = p x * (d : ℝ) ∧
      f x = entFidelity (fun X => Λ (fun i j => (w i : ℂ) * (w j : ℂ) * X i j)) ∧
      (∀ ε > 0, 1 - ε ≤ entFidelity Λ → IsCode (fun _ : Fin 0 → ℝ => A) n d ε) := by
    filter_upwards [hFac] with x hx
    obtain ⟨w,F,G,hF,hG,hw,hTr,hFid⟩ := hx
    let Λ := G ∘ Q 0 ∘ F
    have hΛ : IsTraceClassChannel Λ := traceClassChannel_comp (traceClassChannel_comp hF hQC) hG
    exact ⟨w,Λ,hΛ,hw,hTr,hFid,fun ε _ hε => recordless_code_of_fidelity A Q hQ F G hF hG hε⟩
  obtain ⟨p',a,h,_,hp',hp1',hBranch,hData,hDecode⟩ :=
    record_filter_witnesses_of_logical_channels (fun _ : Fin 0 → ℝ => A) hd p f hp hf hp1 hBr
  exact ⟨p',f,a,h,hp',hf,hp1',hfAvg,hBranch,hData,hDecode⟩

end GaussRepeaterNoGo.ChoiCodeReduction

namespace GaussRepeaterNoGo

theorem _root_.solution {N K : ℕ}
    (R : (Fin K → ℝ) → OscillatorKernel (Fin N) → OscillatorKernel (Fin N))
    (A : OscillatorKernel (Fin N) → OscillatorKernel (Fin N))
    (hSim :
  ∀ n d, 0 < d →
    ∀ (E : Matrix (Fin d) (Fin d) ℂ → OscillatorKernel (Fin n × Fin N))
      (P : (Fin n → Fin K → ℝ) →
        OscillatorKernel (Fin n × Fin N) → OscillatorKernel (Fin n × Fin N))
      (D : (Fin n → Fin K → ℝ) →
        OscillatorKernel (Fin n × Fin N) → Matrix (Fin d) (Fin d) ℂ),
      IsTraceClassChannel E → IsTensorPowerInstr R n P → (∀ x, IsTraceClassChannel (D x)) →
      ∃ Q : (Fin n → Fin 0 → ℝ) →
          OscillatorKernel (Fin n × Fin N) → OscillatorKernel (Fin n × Fin N),
        IsTensorPowerInstr (fun _ : Fin 0 → ℝ => A) n Q ∧
        (∀ᵐ x, ∃ (w : Fin d → ℝ)
            (F : Matrix (Fin d) (Fin d) ℂ → OscillatorKernel (Fin n × Fin N))
            (G : OscillatorKernel (Fin n × Fin N) → Matrix (Fin d) (Fin d) ℂ),
          IsTraceClassChannel F ∧ IsTraceClassChannel G ∧ (∀ i, 0 ≤ w i) ∧
          (∑ i, (w i)^2) = (∑' b, (P x (E ((((d : ℝ)⁻¹ : ℝ) : ℂ) • 1)) b b).re) * (d : ℝ) ∧
          entFidelity (fun X => D x (P x (E X))) =
            entFidelity (fun X => G (Q 0 (F (fun i j => (w i : ℂ) * (w j : ℂ) * X i j)))))) :
    ∀ n d δ, 0 < d → 0 < δ → δ < 1 → IsCode R n d δ →
      ∃ (p f : (Fin n → Fin K → ℝ) → ℝ)
        (a : (Fin n → Fin K → ℝ) → Fin d → Hilbert ℕ) (h : (Fin n → Fin K → ℝ) → Fin d → ℝ),
        Integrable p ∧ Integrable f ∧ (∫ x, p x) = 1 ∧ 1 - δ ≤ ∫ x, f x ∧
        (∀ᵐ x, 0 ≤ p x ∧ (p x = 0 → f x ≤ 0)) ∧
        (∀ᵐ x, (∀ i, ‖a x i‖ ≤ 1) ∧ (∀ i, 0 ≤ h x i) ∧ (∑ i, (h x i)^2 = (d : ℝ)) ∧
          f x ≤ p x * (‖∑ i, h x i • a x i‖ / d)^2) ∧
        (∀ x, 0 < p x → ∀ ε > 0, (1 - ε) * (d : ℝ)^2 ≤ ‖∑ i, a x i‖^2 → IsCode (fun _ : Fin 0 → ℝ => A) n d ε) := by
  exact ChoiCodeReduction.block_record_filter_reduction R A hSim

end GaussRepeaterNoGo
