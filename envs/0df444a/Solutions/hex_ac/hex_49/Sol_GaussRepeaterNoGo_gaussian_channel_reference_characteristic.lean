-- Prove2me | solution 1 for GaussRepeaterNoGo.gaussian_channel_reference_characteristic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T09:38:31.229857+00:00
-- url     : https://prove2.me/submissions/6cee4b81-a962-46aa-a300-c80cc8e6c580

import Mathlib
import Theorems.hex_09.hex_9c.Thm_GaussRepeaterNoGo_traceClassChannel_map_density_countable_ancilla
import Theorems.hex_c8.hex_a4.Thm_BosonicLearn_effect_trace_pairing
import Theorems.hex_c6.hex_fc.Thm_BosonicLearn_displacementMatrix_unitary
import Theorems.hex_2f.hex_97.Thm_BosonicLearn_displacementMatrix_prod_mul
import Definitions.hex_8d.hex_51.Def_GaussRepeaterNoGo_Capacity

open Matrix
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State tensorApply)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel oscillatorCharacteristic)

open scoped ENNReal ComplexOrder
open Matrix
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsDensity NuclearExpansion tensorApply IsTraceClassChannel State)

namespace GaussRepeaterNoGo.ReferenceVerification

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

end GaussRepeaterNoGo.ReferenceVerification

open Matrix
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass tensorApply)

namespace GaussRepeaterNoGo.ReferenceVerification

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

end GaussRepeaterNoGo.ReferenceVerification


open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)

namespace GaussRepeaterNoGo.ReferenceVerification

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

end GaussRepeaterNoGo.ReferenceVerification


namespace GaussRepeaterNoGo.ReferenceVerification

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

end GaussRepeaterNoGo.ReferenceVerification

namespace GaussRepeaterNoGo.ReferenceVerification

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

end GaussRepeaterNoGo.ReferenceVerification


namespace GaussRepeaterNoGo.ReferenceVerification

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

end GaussRepeaterNoGo.ReferenceVerification

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsDensity tensorApply)

namespace GaussRepeaterNoGo.ReferenceVerification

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

end GaussRepeaterNoGo.ReferenceVerification

open MeasureTheory Matrix Filter
open scoped ENNReal
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsDensity NuclearExpansion)

namespace GaussRepeaterNoGo.ReferenceVerification

private theorem twoExponent_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

private def diagonalVector {I : Type} (c : I → ℂ) {b : ℝ} (_hb : 0 ≤ b) (hc : ∀ i, ‖c i‖ ≤ b)
    (u : Hilbert I) : Hilbert I := by
  refine ⟨fun i => c i * u i, (memℓp_gen_iff twoExponent_pos).mpr ?_⟩
  have hs := (memℓp_gen_iff twoExponent_pos).mp u.property
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hs ⊢
  refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_) (hs.mul_left (b^2))
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc i) 2) (sq_nonneg _)

private theorem diagonalVector_norm_le {I : Type} (c : I → ℂ) {b : ℝ} (hb : 0 ≤ b) (hc : ∀ i, ‖c i‖ ≤ b)
    (u : Hilbert I) : ‖diagonalVector c hb hc u‖ ≤ b * ‖u‖ := by
  apply lp.norm_le_of_tsum_le twoExponent_pos (mul_nonneg hb (norm_nonneg _))
  rw [Real.mul_rpow hb (norm_nonneg _), lp.norm_rpow_eq_tsum twoExponent_pos u]
  have hs := (memℓp_gen_iff twoExponent_pos).mp u.property
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hs ⊢
  rw [← tsum_mul_left]
  have hleft := (memℓp_gen_iff twoExponent_pos).mp (diagonalVector c hb hc u).property
  simp only [ENNReal.toReal_ofNat,Real.rpow_two] at hleft
  apply hleft.tsum_le_tsum _ (hs.mul_left (b^2))
  intro i
  change ‖c i * u i‖ ^ 2 ≤ _
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc i) 2) (sq_nonneg _)

private def diagonalCongr {I : Type} (c : I → ℂ) (X : Matrix I I ℂ) : Matrix I I ℂ :=
  fun i j => c i * X i j * star (c j)

private theorem diagonalCongr_traceClass {I : Type} (c : I → ℂ) {b : ℝ} (hb : 0 ≤ b) (hc : ∀ i, ‖c i‖ ≤ b)
    {X : Matrix I I ℂ} (hX : IsTraceClass X) : IsTraceClass (diagonalCongr c X) := by
  obtain ⟨R⟩ := hX
  let E := diagonalVector c hb hc
  refine ⟨⟨fun n => E (R.left n), fun n => E (R.right n), ?_, ?_⟩⟩
  · refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun n => ?_) (R.summable.mul_left (b^2))
    have hm := mul_le_mul (diagonalVector_norm_le c hb hc (R.left n)) (diagonalVector_norm_le c hb hc (R.right n))
      (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))
    exact hm.trans_eq (by ring)
  · intro i j
    simp only [diagonalCongr,R.coefficients,← tsum_mul_left,← tsum_mul_right]
    apply tsum_congr
    intro n
    change c i * (R.left n i * star (R.right n j)) * star (c j) =
      (c i * R.left n i) * star (c j * R.right n j)
    rw [star_mul]
    ring

private theorem diagonalCongr_positive {I : Type} (c : I → ℂ) {X : Matrix I I ℂ} (hX : IsPosOp X) :
    IsPosOp (diagonalCongr c X) := by
  intro s z
  let u (i : I) := star (c i) * z i
  have h : (∑ i ∈ s, ∑ j ∈ s, star (z i) * diagonalCongr c X i j * z j) =
      ∑ i ∈ s, ∑ j ∈ s, star (u i) * X i j * u j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [u,diagonalCongr,star_mul,star_star]
    ring
  rw [h]
  exact hX s u

/-- The finite corner of a kernel, embedded into the same coefficient space. -/
def finiteFockCorner {I : Type} [DecidableEq I] (s : Finset I) (X : Matrix I I ℂ) : Matrix I I ℂ :=
  diagonalCongr (fun i => if i ∈ s then 1 else 0) X

private def outsideCorner {I : Type} [DecidableEq I] (s : Finset I) (X : Matrix I I ℂ) : Matrix I I ℂ :=
  diagonalCongr (fun i => if i ∈ s then 0 else 1) X

lemma finiteFockCorner_apply {I : Type} [DecidableEq I] (s : Finset I) (X : Matrix I I ℂ) (i j : I) :
    finiteFockCorner s X i j = if i ∈ s ∧ j ∈ s then X i j else 0 := by
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [finiteFockCorner,diagonalCongr,hi,hj]

private theorem outsideCorner_apply {I : Type} [DecidableEq I] (s : Finset I) (X : Matrix I I ℂ) (i j : I) :
    outsideCorner s X i j = if i ∉ s ∧ j ∉ s then X i j else 0 := by
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [outsideCorner,diagonalCongr,hi,hj]

lemma traceClass_finiteFockCorner {I : Type} [DecidableEq I] (s : Finset I) {X : Matrix I I ℂ} (hX : IsTraceClass X) :
    IsTraceClass (finiteFockCorner s X) :=
  diagonalCongr_traceClass _ zero_le_one (fun i => by by_cases hi : i ∈ s <;> simp [hi]) hX

private theorem traceClass_outsideCorner {I : Type} [DecidableEq I] (s : Finset I) {X : Matrix I I ℂ} (hX : IsTraceClass X) :
    IsTraceClass (outsideCorner s X) :=
  diagonalCongr_traceClass _ zero_le_one (fun i => by by_cases hi : i ∈ s <;> simp [hi]) hX

lemma positive_finiteFockCorner {I : Type} [DecidableEq I] (s : Finset I) {X : Matrix I I ℂ} (hX : IsPosOp X) :
    IsPosOp (finiteFockCorner s X) := diagonalCongr_positive _ hX

private theorem positive_outsideCorner {I : Type} [DecidableEq I] (s : Finset I) {X : Matrix I I ℂ} (hX : IsPosOp X) :
    IsPosOp (outsideCorner s X) := diagonalCongr_positive _ hX

lemma realTrace_finiteFockCorner {I : Type} [DecidableEq I] (s : Finset I) (X : Matrix I I ℂ) :
    realTrace (finiteFockCorner s X) = ∑ i ∈ s, (X i i).re := by
  unfold realTrace
  simp only [finiteFockCorner_apply, and_self, apply_ite, Complex.zero_re]
  simpa only [Set.indicator, Finset.mem_coe] using (sum_eq_tsum_indicator (fun i => (X i i).re) s).symm

private theorem realTrace_outsideCorner {I : Type} [DecidableEq I] (s : Finset I) {X : Matrix I I ℂ}
    (hX : IsTraceClass X) : realTrace (outsideCorner s X) = realTrace X - realTrace (finiteFockCorner s X) := by
  apply eq_sub_of_add_eq
  rw [← realTrace_add (traceClass_outsideCorner s hX) (traceClass_finiteFockCorner s hX)]
  unfold realTrace
  apply tsum_congr
  intro i
  by_cases hi : i ∈ s <;> simp [finiteFockCorner_apply,outsideCorner_apply,hi]

/-- Approximate a density by a finite corner with an order decomposition whose two positive
trace-class terms have arbitrarily small total trace. -/
theorem density_finite_corner_positive_error {I : Type} [DecidableEq I]
    {X : Matrix I I ℂ} (hX : IsDensity X) (ε : ℝ) (hε : 0 < ε) :
    ∃ (s : Finset I) (D E : Matrix I I ℂ),
      IsTraceClass D ∧ IsTraceClass E ∧ IsPosOp D ∧ IsPosOp E ∧
      X = finiteFockCorner s X + (D - E) ∧ realTrace D + realTrace E < ε := by
  let scale : ℝ := ε/4
  have hl : 0 < scale := by dsimp [scale]; positivity
  let e := ε / (2 * (3 + 2 * scale⁻¹))
  have he : 0 < e := by dsimp [e]; positivity
  have hta : realTrace X = 1 := hX.2.2.2
  have htₛ : HasSum (fun i => (X i i).re) 1 := hta ▸ (sum_reDiag hX.1).hasSum
  have hlarge := (tendsto_order.1 htₛ).1 (1-e) (by linarith)
  obtain ⟨s,hs⟩ := hlarge.exists
  let A := finiteFockCorner s X
  let B := outsideCorner s X
  have htA₁ : realTrace A ≤ 1 := by
    rw [realTrace_finiteFockCorner]
    rw [← hta]
    exact (sum_reDiag hX.1).sum_le_tsum s (fun i _ => posOp_diag_nonneg hX.2.1 i)
  have htB : realTrace B < e := by
    unfold B
    rw [realTrace_outsideCorner s hX.1, realTrace_finiteFockCorner, hta]
    linarith
  let C := diagonalCongr (fun i => if i ∈ s then (Real.sqrt scale : ℂ) else ((Real.sqrt scale)⁻¹ : ℝ)) X
  let E := (scale : ℂ) • A + ((1 + scale⁻¹ : ℝ) : ℂ) • B
  let D := C + (2 : ℂ) • B
  have hsr : 0 < Real.sqrt scale := Real.sqrt_pos.2 hl
  have hscp : (Real.sqrt scale)^2 = scale := Real.sq_sqrt hl.le
  have hinv : (Real.sqrt scale)⁻¹ ^ 2 = scale⁻¹ := by rw [inv_pow,hscp]
  have hC : IsTraceClass C := diagonalCongr_traceClass _ (b := max (Real.sqrt scale) (Real.sqrt scale)⁻¹)
    (le_trans hsr.le (le_max_left _ _)) (fun i => by
      by_cases hi : i ∈ s
      · rw [if_pos hi, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsr.le]
        exact le_max_left _ _
      · rw [if_neg hi, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hsr.le)]
        exact le_max_right _ _) hX.1
  have hA := traceClass_finiteFockCorner s hX.1
  have hB := traceClass_outsideCorner s hX.1
  have hpA := positive_finiteFockCorner s hX.2.1
  have hpB := positive_outsideCorner s hX.2.1
  have hD : IsTraceClass D := traceClass_add hC (traceClass_scalar _ hB)
  have hE : IsTraceClass E := traceClass_add (traceClass_scalar _ hA) (traceClass_scalar _ hB)
  refine ⟨s,D,E,hD,hE, posOp_add (diagonalCongr_positive _ hX.2.1)
    (posOp_real_smul 2 zero_le_two hpB), posOp_add (posOp_real_smul scale hl.le hpA)
    (posOp_real_smul _ (by positivity) hpB),?_,?_⟩
  · ext i j
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
      simp only [A,B,C,D,E,finiteFockCorner_apply,outsideCorner_apply,diagonalCongr,hi,hj,
        not_true_eq_false,not_false_eq_true,and_true,and_false,false_and,if_true,if_false,
        Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Complex.star_def,Complex.conj_ofReal,
        zero_mul,mul_zero,add_zero,zero_add,sub_zero]
    · have hzc : (Real.sqrt scale : ℂ)^2 = (scale : ℂ) := by exact_mod_cast hscp
      linear_combination -X i j * hzc
    · have hzc : (Real.sqrt scale : ℂ) * ((Real.sqrt scale)⁻¹ : ℝ) = 1 := by exact_mod_cast mul_inv_cancel₀ hsr.ne'
      linear_combination -X i j * hzc
    · have hzc : ((Real.sqrt scale)⁻¹ : ℝ) * (Real.sqrt scale : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hsr.ne'
      linear_combination -X i j * hzc
    · have hzc : (((Real.sqrt scale)⁻¹ : ℝ) : ℂ)^2 = ((scale⁻¹ : ℝ) : ℂ) := by exact_mod_cast hinv
      push_cast at hzc ⊢
      linear_combination -X i j * hzc
  · have htC : realTrace C = scale * realTrace A + scale⁻¹ * realTrace B := by
      rw [← realTrace_real_smul scale, ← realTrace_real_smul scale⁻¹,
        ← realTrace_add (traceClass_scalar _ hA) (traceClass_scalar _ hB)]
      unfold realTrace
      apply tsum_congr
      intro i
      by_cases hi : i ∈ s
      · have hzc : (Real.sqrt scale : ℂ)^2 = (scale : ℂ) := by exact_mod_cast hscp
        have eq : C i i = (((scale : ℂ) • A + ((scale⁻¹ : ℝ) : ℂ) • B)) i i := by
          simp [C,diagonalCongr,A,B,finiteFockCorner_apply,outsideCorner_apply,hi,Complex.star_def]
          linear_combination X i i * hzc
        rw [eq]
      · have hzc : (((Real.sqrt scale)⁻¹ : ℝ) : ℂ)^2 = ((scale⁻¹ : ℝ) : ℂ) := by exact_mod_cast hinv
        have eq : C i i = (((scale : ℂ) • A + ((scale⁻¹ : ℝ) : ℂ) • B)) i i := by
          simp [C,diagonalCongr,A,B,finiteFockCorner_apply,outsideCorner_apply,hi,Complex.star_def]
          push_cast at hzc ⊢
          linear_combination X i i * hzc
        rw [eq]
    have hEa : realTrace E = scale * realTrace A + (1+scale⁻¹) * realTrace B := by
      change realTrace ((scale : ℂ) • A + ((1+scale⁻¹ : ℝ) : ℂ) • B) = _
      rw [realTrace_add (traceClass_scalar (scale : ℂ) (show IsTraceClass A from hA))
        (traceClass_scalar (((1+scale⁻¹ : ℝ) : ℂ)) (show IsTraceClass B from hB)), realTrace_real_smul, realTrace_real_smul]
    have hDa : realTrace D = realTrace C + 2 * realTrace B := by
      change realTrace (C + (2 : ℂ) • B) = _
      rw [realTrace_add hC (traceClass_scalar (2 : ℂ) (show IsTraceClass B from hB)),
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, realTrace_real_smul]
    rw [hEa,hDa,htC]
    have hbnd := mul_lt_mul_of_pos_left htB (show 0 < 3 + 2*scale⁻¹ by positivity)
    have hf : (3+2*scale⁻¹) * e = ε/2 := by unfold e; field_simp
    have hAA := mul_le_mul_of_nonneg_left htA₁ hl.le
    rw [hf] at hbnd
    dsimp [scale] at hbnd hAA ⊢
    linarith only [hbnd,hAA]

end GaussRepeaterNoGo.ReferenceVerification

namespace GaussRepeaterNoGo.ReferenceVerification

/-- A dense orbit and another orbit with its Gram kernel determine an isometric intertwiner.
The common scalar action is the phase in the Weyl relation when the orbits consist of
Weyl displacements of the vacuum and a symplectically transformed vacuum. -/
theorem isometric_intertwiner_of_dense_gram {ι J H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (f g : ι → H) (hd : Dense (Submodule.span ℂ (Set.range f) : Set H))
    (hGram : ∀ i k, inner ℂ (f i) (f k) = inner ℂ (g i) (g k))
    (A B : J → H →L[ℂ] H) (shift : J → ι → ι) (phase : J → ι → ℂ)
    (hA : ∀ j i, A j (f i) = phase j i • f (shift j i))
    (hB : ∀ j i, B j (g i) = phase j i • g (shift j i)) :
    ∃ U : H →ₗᵢ[ℂ] H, (∀ i, U (f i) = g i) ∧ ∀ j x, U (A j x) = B j (U x) := by
  classical
  let F := Finsupp.linearCombination ℂ f
  let G := Finsupp.linearCombination ℂ g
  have hFD : DenseRange F := by
    change Dense (LinearMap.range F : Set H)
    rwa [Finsupp.range_linearCombination]
  have hNorm (a : ι →₀ ℂ) : ‖G a‖ = ‖F a‖ := by
    have h : inner ℂ (G a) (G a) = inner ℂ (F a) (F a) := by
      simp only [F,G,Finsupp.linearCombination_apply,Finsupp.sum, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right, hGram]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    change ((‖G a‖ : ℝ) : ℂ)^2 = ((‖F a‖ : ℝ) : ℂ)^2 at h
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact_mod_cast h
  let T := G.extendOfNorm F
  have hTF (a : ι →₀ ℂ) : T (F a) = G a :=
    LinearMap.extendOfNorm_eq hFD ⟨1, fun b => by simp [hNorm b]⟩ a
  have hTN (x : H) : ‖T x‖ = ‖x‖ := by
    refine hFD.induction (fun x hx => ?_) (isClosed_eq (by fun_prop) (by fun_prop)) x
    obtain ⟨a,rfl⟩ := hx
    rw [hTF,hNorm]
  let U : H →ₗᵢ[ℂ] H := ⟨T.toLinearMap,hTN⟩
  have hU (i : ι) : U (f i) = g i := by
    simpa [F,G,U] using hTF (Finsupp.single i 1)
  refine ⟨U,hU,fun j x => ?_⟩
  have hLin : (T.comp (A j)).toLinearMap.comp F = ((B j).comp T).toLinearMap.comp F := by
    apply Finsupp.lhom_ext
    intro i c
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      F, Finsupp.linearCombination_single, map_smul]
    change c • U (A j (f i)) = c • B j (U (f i))
    rw [hA, map_smul, hU, hU, hB]
  refine hFD.induction (fun y hy => ?_) (isClosed_eq (by fun_prop) (by fun_prop)) x
  obtain ⟨a,rfl⟩ := hy
  exact DFunLike.congr_fun hLin a

end GaussRepeaterNoGo.ReferenceVerification

open Matrix
open scoped ENNReal
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

namespace GaussRepeaterNoGo.ReferenceVerification

noncomputable def numberBasis (I : Type) : HilbertBasis I ℂ (Hilbert I) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

private theorem numberBasis_apply {I : Type} [DecidableEq I] (i j : I) :
    numberBasis I i j = if j = i then 1 else 0 := by
  rw [← (numberBasis I).repr_symm_single i]
  change lp.single (E := fun _ : I => ℂ) 2 i (1 : ℂ) j = _
  simp [lp.single_apply,Pi.single_apply]

/-- A kernel whose columns have Kronecker Gram matrix acts isometrically on the full occupation space. -/
theorem kernel_isometry_of_orthonormal_columns {I : Type} [DecidableEq I] (M : Matrix I I ℂ)
    (hM : ∀ i j, HasSum (fun k => star (M k i) * M k j) (if i = j then 1 else 0)) :
    ∃ U : Hilbert I →ₗᵢ[ℂ] Hilbert I, ∀ x i, HasSum (fun j => M i j * x j) (U x i) := by
  have hs (j : I) : Summable (fun k => ‖M k j‖ ^ (2 : ℝ≥0∞).toReal) := by
    have h := Complex.reCLM.hasSum (hM j j)
    simpa only [Complex.reCLM_apply, Complex.star_def, if_pos rfl, Complex.one_re, mul_comm,
      Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm, ENNReal.toReal_ofNat, Real.rpow_two] using h.summable
  let g (j : I) : Hilbert I := ⟨fun k => M k j, (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr (hs j)⟩
  let f := numberBasis I
  have hGram (i j : I) : inner ℂ (f i) (f j) = inner ℂ (g i) (g j) := by
    rw [orthonormal_iff_ite.mp f.orthonormal]
    rw [lp.inner_eq_tsum]
    rw [← (hM i j).tsum_eq]
    apply tsum_congr
    intro k
    rw [RCLike.inner_apply]
    change star (M k i) * M k j = M k j * star (M k i)
    ac_rfl
  have hf : Dense (Submodule.span ℂ (Set.range f) : Set (Hilbert I)) := by
    rw [dense_iff_closure_eq]
    change ((Submodule.span ℂ (Set.range f)).topologicalClosure : Set (Hilbert I)) = _
    rw [f.dense_span]
    rfl
  obtain ⟨U,hU,_⟩ := isometric_intertwiner_of_dense_gram (J := Empty) f g hf hGram
    Empty.elim Empty.elim (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim)
  refine ⟨U,fun x i => ?_⟩
  have h := (lp.evalCLM ℂ (fun _ : I => ℂ) 2 i).hasSum (U.toContinuousLinearMap.hasSum (f.hasSum_repr x))
  refine h.congr_fun fun j => ?_
  have hj : f.repr x j = x j := rfl
  change M i j * x j = (U (f.repr x j • f j)) i
  rw [map_smul,hU,hj]
  change M i j * x j = x j * M i j
  ac_rfl

noncomputable def productDisplacement {I : Type} [Fintype I] (a : I → ℂ) :
    Matrix (Occupation I) (Occupation I) ℂ := fun u v => ∏ j, displacementMatrix (a j) (u j) (v j)

private theorem productDisplacement_columns {I : Type} [Fintype I] [DecidableEq I] (a : I → ℂ)
    (hStar : ∀ z u v, displacementMatrix (-z) u v = star (displacementMatrix z v u))
    (hZero : ∀ u v, displacementMatrix 0 u v = if u = v then 1 else 0)
    (hMul : ∀ (a b : I → ℂ) (u v : Occupation I),
      HasSum (fun w => productDisplacement a u w * productDisplacement b w v)
        (∏ j, Complex.exp ((a j * star (b j) - star (a j) * b j) / 2) * displacementMatrix (a j + b j) (u j) (v j)))
    (u v : Occupation I) :
    HasSum (fun w => star (productDisplacement a w u) * productDisplacement a w v) (if u = v then 1 else 0) := by
  have hleft (w : Occupation I) : productDisplacement (-a) u w = star (productDisplacement a w u) := by
    unfold productDisplacement
    simp [star_prod,hStar]
  have hr (j : I) : (-a j * star (a j) - star (-a j) * a j) / 2 = 0 := by
    simp only [star_neg]
    ring
  have h := hMul (-a) a u v
  simp only [hleft,hr,Complex.exp_zero,one_mul,Pi.neg_apply,neg_add_cancel,hZero] at h
  by_cases huv : u = v
  · subst v
    simpa using h
  · obtain ⟨j,hj⟩ : ∃ j, u j ≠ v j := by simpa [funext_iff] using huv
    have hp : (∏ j, if u j = v j then (1 : ℂ) else 0) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
    rw [hp] at h
    simpa [huv] using h

/-- The product of number-basis Weyl matrices gives an actual isometric operator in the full Fock space. -/
theorem product_displacement_isometric_action_core {I : Type} [Fintype I] [DecidableEq I]
    (a : I → ℂ)
    (hStar : ∀ z u v, displacementMatrix (-z) u v = star (displacementMatrix z v u))
    (hZero : ∀ u v, displacementMatrix 0 u v = if u = v then 1 else 0)
    (hMul : ∀ (a b : I → ℂ) (u v : Occupation I),
      HasSum (fun w => productDisplacement a u w * productDisplacement b w v)
        (∏ j, Complex.exp ((a j * star (b j) - star (a j) * b j) / 2) * displacementMatrix (a j + b j) (u j) (v j))) :
    ∃ U : Hilbert (Occupation I) →ₗᵢ[ℂ] Hilbert (Occupation I),
      ∀ x u, HasSum (fun v => productDisplacement a u v * x v) (U x u) :=
  kernel_isometry_of_orthonormal_columns _ (productDisplacement_columns a hStar hZero hMul)

noncomputable def displacementPhase {I : Type} [Fintype I] (a b : I → ℂ) : ℂ :=
  ∏ j, Complex.exp ((a j * star (b j) - star (a j) * b j) / 2)

theorem matrix_action_on_number {I : Type} [DecidableEq I] (M : Matrix I I ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I) (hU : ∀ x i, HasSum (fun j => M i j * x j) (U x i)) (i j : I) :
    U (numberBasis I j) i = M i j := by
  have h := (hU (numberBasis I j) i).tsum_eq.symm
  rw [h, tsum_eq_single j]
  · simp [numberBasis_apply]
  · intro k hk
    simp [numberBasis_apply,hk]

/-- A Fock-space action of all displacement kernels satisfying the Weyl multiplication law. -/
theorem product_displacement_weyl_action_core {I : Type} [Fintype I] [DecidableEq I]
    (hStar : ∀ z u v, displacementMatrix (-z) u v = star (displacementMatrix z v u))
    (hZero : ∀ u v, displacementMatrix 0 u v = if u = v then 1 else 0)
    (hMul : ∀ (a b : I → ℂ) (u v : Occupation I),
      HasSum (fun w => productDisplacement a u w * productDisplacement b w v)
        (∏ j, Complex.exp ((a j * star (b j) - star (a j) * b j) / 2) * displacementMatrix (a j + b j) (u j) (v j))) :
    ∃ W : (I → ℂ) → Hilbert (Occupation I) →ₗᵢ[ℂ] Hilbert (Occupation I),
      (∀ a x u, HasSum (fun v => productDisplacement a u v * x v) (W a x u)) ∧
      W 0 = LinearIsometry.id ∧
      ∀ a b x, W a (W b x) = displacementPhase a b • W (a+b) x := by
  classical
  choose W hW using fun a => product_displacement_isometric_action_core a hStar hZero hMul
  have hcol (a : I → ℂ) (u v : Occupation I) := matrix_action_on_number _ (W a) (hW a) u v
  have h0 (u v : Occupation I) : productDisplacement 0 u v = if u = v then 1 else 0 := by
    unfold productDisplacement
    simp only [Pi.zero_apply,hZero]
    split_ifs with huv
    · subst v; simp
    · obtain ⟨i,hi⟩ : ∃ i, u i ≠ v i := by simpa [funext_iff] using huv
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  refine ⟨W,hW,?_,?_⟩
  · ext x u
    have hx := (hW 0 x u).tsum_eq.symm
    change W 0 x u = x u
    rw [hx,tsum_eq_single u]
    · simp [h0]
    · intro v hv
      simp [h0, Ne.symm hv]
  · intro a b x
    have he (v : Occupation I) : W a (W b (numberBasis (Occupation I) v)) =
        displacementPhase a b • W (a+b) (numberBasis (Occupation I) v) := by
      ext u
      change W a (W b (numberBasis (Occupation I) v)) u =
          displacementPhase a b * W (a+b) (numberBasis (Occupation I) v) u
      rw [hcol (a+b)]
      have h := hW a (W b (numberBasis (Occupation I) v)) u
      simp_rw [hcol b] at h
      refine h.unique ?_
      simpa only [displacementPhase,productDisplacement,← Finset.prod_mul_distrib,Pi.add_apply] using hMul a b u v
    let F := (W a).toContinuousLinearMap.comp (W b).toContinuousLinearMap
    let G := displacementPhase a b • (W (a+b)).toContinuousLinearMap
    have hx := (numberBasis (Occupation I)).hasSum_repr x
    have hF := F.hasSum hx
    have hG := G.hasSum hx
    change F x = G x
    apply hF.unique
    exact hG.congr_fun (fun v => by
      rw [map_smul,map_smul]
      exact congrArg (fun w : Hilbert (Occupation I) => (numberBasis (Occupation I)).repr x v • w) (he v))


end GaussRepeaterNoGo.ReferenceVerification

open Matrix Filter
open scoped ENNReal ComplexOrder
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass NuclearExpansion)

namespace GaussRepeaterNoGo.ReferenceVerification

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

end GaussRepeaterNoGo.ReferenceVerification

open Matrix
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (NuclearExpansion IsTraceClass)

namespace GaussRepeaterNoGo.ReferenceVerification

/-- The coefficient trace of a bounded operator against a trace-class kernel. -/
noncomputable def matrixPairing {I : Type} (E X : Matrix I I ℂ) : ℂ :=
  ∑' i, ∑' j, E i j * X j i

theorem matrixPairing_summable {I : Type} (E : Matrix I I ℂ) (W : Hilbert I →ₗᵢ[ℂ] Hilbert I)
    (hW : ∀ (z : Hilbert I) (i : I), HasSum (fun j => E i j * z j) (W z i))
    {X : Matrix I I ℂ} (hX : IsTraceClass X) :
    (∀ i, Summable fun j => E i j * X j i) ∧ Summable (fun i => ∑' j, E i j * X j i) := by
  obtain ⟨R⟩ := hX
  obtain ⟨h₁,h₂,_,_⟩ := BosonicLearn.effect_trace_pairing E W.toContinuousLinearMap hW X R
  exact ⟨h₁,h₂⟩

theorem matrixPairing_positive_norm_le {I : Type} [Countable I]
    (E : Matrix I I ℂ) (W : Hilbert I →ₗᵢ[ℂ] Hilbert I)
    (hW : ∀ (z : Hilbert I) (i : I), HasSum (fun j => E i j * z j) (W z i))
    {X : Matrix I I ℂ} (hX : IsTraceClass X) (hp : IsPosOp X) :
    ‖matrixPairing E X‖ ≤ realTrace X := by
  obtain ⟨f,hf,ht,he⟩ := positive_gram_expansion hp (sum_reDiag hX)
  let R : NuclearExpansion X := ⟨f,f,hf,he⟩
  obtain ⟨_,_,hs,h⟩ := BosonicLearn.effect_trace_pairing E W.toContinuousLinearMap hW X R
  change matrixPairing E X = ∑' k, inner ℂ (f k) (W (f k)) at h
  change Summable (fun k => inner ℂ (f k) (W (f k))) at hs
  rw [h,← ht]
  refine (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum (fun k => ?_) hf)
  simpa only [LinearIsometry.norm_map] using norm_inner_le_norm (𝕜 := ℂ) (f k) (W (f k))

theorem matrixPairing_add {I : Type} (E : Matrix I I ℂ) (W : Hilbert I →ₗᵢ[ℂ] Hilbert I)
    (hW : ∀ (z : Hilbert I) (i : I), HasSum (fun j => E i j * z j) (W z i))
    {X Y : Matrix I I ℂ} (hX : IsTraceClass X) (hY : IsTraceClass Y) :
    matrixPairing E (X + Y) = matrixPairing E X + matrixPairing E Y := by
  obtain ⟨hX₁,hX₂⟩ := matrixPairing_summable E W hW hX
  obtain ⟨hY₁,hY₂⟩ := matrixPairing_summable E W hW hY
  unfold matrixPairing
  simp only [Matrix.add_apply,mul_add]
  simp_rw [fun i => (hX₁ i).tsum_add (hY₁ i)]
  exact hX₂.tsum_add hY₂

theorem matrixPairing_smul {I : Type} (E : Matrix I I ℂ) (c : ℂ) (X : Matrix I I ℂ) :
    matrixPairing E (c • X) = c * matrixPairing E X := by
  unfold matrixPairing
  simp only [Matrix.smul_apply,smul_eq_mul]
  simp_rw [show ∀ i j, E i j * (c * X j i) = c * (E i j * X j i) from fun i j => by ring,tsum_mul_left]

theorem matrixPairing_sub {I : Type} (E : Matrix I I ℂ) (W : Hilbert I →ₗᵢ[ℂ] Hilbert I)
    (hW : ∀ (z : Hilbert I) (i : I), HasSum (fun j => E i j * z j) (W z i))
    {X Y : Matrix I I ℂ} (hX : IsTraceClass X) (hY : IsTraceClass Y) :
    matrixPairing E (X - Y) = matrixPairing E X - matrixPairing E Y := by
  rw [sub_eq_add_neg,← neg_one_smul ℂ Y,
    matrixPairing_add E W hW hX (traceClass_scalar (-1) hY),matrixPairing_smul]
  ring

end GaussRepeaterNoGo.ReferenceVerification

open Matrix
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (NuclearExpansion IsTraceClass)

namespace GaussRepeaterNoGo.ReferenceVerification

/-- The pairing with a bounded isometry agrees with the reversed order of the
coefficient trace when the adjoint is represented by the inverse isometry. -/
theorem matrixPairing_reverse {I : Type}
    (E F : Matrix I I ℂ) (U V : Hilbert I →ₗᵢ[ℂ] Hilbert I)
    (hU : ∀ (z : Hilbert I) (i : I), HasSum (fun j => E i j * z j) (U z i))
    (hV : ∀ (z : Hilbert I) (i : I), HasSum (fun j => F i j * z j) (V z i))
    (hstar : ∀ i j, star (F i j) = E j i) (hInv : ∀ z, U (V z) = z)
    {X : Matrix I I ℂ} (hX : IsTraceClass X) :
    (∑' i, ∑' j, X i j * E j i) = matrixPairing E X := by
  classical
  obtain ⟨R⟩ := hX
  let Y : Matrix I I ℂ := fun i j => star (X j i)
  let S : NuclearExpansion Y := ⟨R.right,R.left,by simpa [mul_comm] using R.summable,fun i j => by
    change star (X j i) = ∑' n, R.right n i * star (R.left n j)
    rw [R.coefficients j i,tsum_star]
    exact tsum_congr fun n => by rw [star_mul,star_star]⟩
  have he := (BosonicLearn.effect_trace_pairing E U.toContinuousLinearMap hU X R).2.2.2
  have hf := congrArg star (BosonicLearn.effect_trace_pairing F V.toContinuousLinearMap hV Y S).2.2.2
  have hterm (i j : I) : star (F i j * Y j i) = X i j * E j i := by
    change star (F i j * star (X i j)) = X i j * E j i
    rw [star_mul,hstar,star_star]
  simp_rw [tsum_star,hterm] at hf
  change (∑' i, ∑' j, X i j * E j i) = ∑' n, star (inner ℂ (R.left n) (V (R.right n))) at hf
  have hinner (n : ℕ) : star (inner ℂ (R.left n) (V (R.right n))) =
      inner ℂ (R.right n) (U (R.left n)) := calc
    _ = inner ℂ (V (R.right n)) (R.left n) := inner_conj_symm _ _
    _ = inner ℂ (U (V (R.right n))) (U (R.left n)) := (U.inner_map_map _ _).symm
    _ = _ := congrArg (fun x : Hilbert I => inner ℂ x (U (R.left n))) (hInv _)
  exact hf.trans ((tsum_congr hinner).trans he.symm)

end GaussRepeaterNoGo.ReferenceVerification

open Matrix
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (productCoeff)

namespace GaussRepeaterNoGo.ReferenceVerification

private theorem kernel_column_gram {I : Type} [DecidableEq I] (E : Matrix I I ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I)
    (hU : ∀ (z : Hilbert I) (i : I), HasSum (fun j => E i j * z j) (U z i))
    (i j : I) :
    HasSum (fun k => star (E k i) * E k j) (if i = j then 1 else 0) := by
  let b := numberBasis I
  have h := lp.hasSum_inner (𝕜 := ℂ) (U (b i)) (U (b j))
  have hgram : inner ℂ (U (b i)) (U (b j)) = (if i = j then 1 else 0) :=
    (U.inner_map_map (b i) (b j)).trans (orthonormal_iff_ite.mp b.orthonormal i j)
  rw [hgram] at h
  apply h.congr_fun
  intro k
  have hi := matrix_action_on_number E U hU k i
  have hj := matrix_action_on_number E U hU k j
  rw [RCLike.inner_apply]
  change star (E k i) * E k j = U (b j) k * star (U (b i) k)
  exact (congrArg₂ (fun a b : ℂ => star a * b) hi.symm hj.symm).trans (mul_comm _ _)

/-- The product matrix of two isometries defines an isometry on the basis product. -/
theorem product_kernel_isometry {I A : Type}
    (E : Matrix I I ℂ) (G : Matrix A A ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I) (W : Hilbert A →ₗᵢ[ℂ] Hilbert A)
    (hU : ∀ (z : Hilbert I) (i : I), HasSum (fun j => E i j * z j) (U z i))
    (hW : ∀ (z : Hilbert A) (i : A), HasSum (fun j => G i j * z j) (W z i)) :
    ∃ UW : Hilbert (I × A) →ₗᵢ[ℂ] Hilbert (I × A),
      ∀ (z : Hilbert (I × A)) (i : I × A), HasSum (fun j => productCoeff E G i j * z j) (UW z i) := by
  classical
  apply kernel_isometry_of_orthonormal_columns
  intro i j
  have H₁ := kernel_column_gram E U hU i.1 j.1
  have H₂ := kernel_column_gram G W hW i.2 j.2
  have hs := summable_mul_of_summable_norm H₁.summable.norm H₂.summable.norm
  have ht := tsum_mul_tsum_of_summable_norm H₁.summable.norm H₂.summable.norm
  rw [H₁.tsum_eq,H₂.tsum_eq] at ht
  have he : (if i.1 = j.1 then (1 : ℂ) else 0) * (if i.2 = j.2 then 1 else 0) = (if i = j then 1 else 0) := by
    simp [Prod.ext_iff]
    split <;> split <;> simp_all
  rw [he] at ht
  have h := ht.symm ▸ hs.hasSum
  exact h.congr_fun fun p => by
    unfold productCoeff
    rw [star_mul]
    ring

end GaussRepeaterNoGo.ReferenceVerification

open Matrix
open scoped ComplexOrder
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33
  (IsTraceClass State IsTraceClassChannel tensorApply productCoeff IsDensity)

namespace GaussRepeaterNoGo.ReferenceVerification

private theorem tensorApply_channel_add {I J A : Type} {T : Matrix I I ℂ → Matrix J J ℂ}
    (hT : IsTraceClassChannel T) {X Y : Matrix (I × A) (I × A) ℂ}
    (hX : IsTraceClass X) (hY : IsTraceClass Y) :
    tensorApply T (X + Y) = tensorApply T X + tensorApply T Y := by
  ext ⟨i,a⟩ ⟨j,b⟩
  let e (c : A) (i : I) := (i,c)
  have he (c : A) : Function.Injective (e c) := fun _ _ h => congrArg Prod.fst h
  have h := hT.2.1 (X.submatrix (e a) (e b)) (Y.submatrix (e a) (e b))
    (traceClass_corner hX _ _ (he a) (he b)) (traceClass_corner hY _ _ (he a) (he b))
  exact congrFun (congrFun h i) j

private theorem tensorApply_channel_smul {I J A : Type} {T : Matrix I I ℂ → Matrix J J ℂ}
    (hT : IsTraceClassChannel T) (c : ℂ) {X : Matrix (I × A) (I × A) ℂ} (hX : IsTraceClass X) :
    tensorApply T (c • X) = c • tensorApply T X := by
  ext ⟨i,a⟩ ⟨j,b⟩
  let e (c : A) (i : I) := (i,c)
  have he (c : A) : Function.Injective (e c) := fun _ _ h => congrArg Prod.fst h
  exact congrFun (congrFun (hT.2.2.1 c _ (traceClass_corner hX _ _ (he a) (he b))) i) j

private theorem tensorApply_channel_sub {I J A : Type} {T : Matrix I I ℂ → Matrix J J ℂ}
    (hT : IsTraceClassChannel T) {X Y : Matrix (I × A) (I × A) ℂ}
    (hX : IsTraceClass X) (hY : IsTraceClass Y) :
    tensorApply T (X - Y) = tensorApply T X - tensorApply T Y := by
  rw [sub_eq_add_neg,← neg_one_smul ℂ Y,
    tensorApply_channel_add hT hX (traceClass_scalar (-1) hY),tensorApply_channel_smul hT _ hY]
  simp [sub_eq_add_neg]

private theorem amplified_positive_trace {I J A : Type} [Countable J] [Countable A]
    {T : Matrix I I ℂ → Matrix J J ℂ} (hT : IsTraceClassChannel T)
    {X : Matrix (I × A) (I × A) ℂ} (hX : IsTraceClass X) (hp : IsPosOp X) :
    IsTraceClass (tensorApply T X) ∧ IsPosOp (tensorApply T X) ∧
    realTrace (tensorApply T X) = realTrace X := by
  let p := realTrace X
  rcases (realTrace_nonneg hp).eq_or_lt with hz | hpos
  · have hzero := zero_of_positive_trace_zero hX hp hz.symm
    have hz' : (tensorApply T (0 : Matrix (I × A) (I × A) ℂ)) = 0 := by
      ext i j
      change T 0 i.1 j.1 = _
      have h : T 0 = 0 := by simpa using hT.2.2.1 0 0 traceClass_zero
      rw [h]
      rfl
    rw [hzero,hz']
    exact ⟨traceClass_zero,posSemidef_finite_quad PosSemidef.zero,by simp [realTrace]⟩
  · let Z := ((p⁻¹ : ℝ) : ℂ) • X
    have hZ := traceClass_scalar ((p⁻¹ : ℝ) : ℂ) hX
    have hZd : IsDensity Z := ⟨hZ, posOp_real_smul _ (inv_nonneg.mpr hpos.le) hp, sum_reDiag hZ, by
      change realTrace Z = 1
      rw [realTrace_real_smul, inv_mul_cancel₀ hpos.ne']⟩
    have hY := traceClassChannel_map_density_countable_ancilla T hT (⟨Z,hZd⟩ : State (I × A))
    have hYZ : IsDensity (tensorApply T Z) := hY
    have he : (p : ℂ) • Z = X := by
      dsimp [Z]; rw [smul_smul, mul_inv_cancel₀ hpos.ne',one_smul]
    have he' : tensorApply T X = (p : ℂ) • tensorApply T Z := by
      rw [← tensorApply_channel_smul hT (p : ℂ) hZ,he]
    rw [he']
    exact ⟨traceClass_scalar _ hYZ.1,posOp_real_smul _ hpos.le hYZ.2.1,by
      rw [realTrace_real_smul,show realTrace (tensorApply T Z) = 1 from hYZ.2.2.2,mul_one]⟩

private theorem matrixPairing_product {I A : Type}
    (E : Matrix I I ℂ) (F : Matrix A A ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I) (V : Hilbert A →ₗᵢ[ℂ] Hilbert A)
    (hU : ∀ (z : Hilbert I) (i : I), HasSum (fun j => E i j * z j) (U z i))
    (hV : ∀ (z : Hilbert A) (i : A), HasSum (fun j => F i j * z j) (V z i))
    {X : Matrix I I ℂ} {Y : Matrix A A ℂ} (hX : IsTraceClass X) (hY : IsTraceClass Y) :
    matrixPairing (productCoeff E F) (productCoeff X Y) =
      matrixPairing E X * matrixPairing F Y := by
  obtain ⟨hsx,htx⟩ := matrixPairing_summable E U hU hX
  obtain ⟨hsy,hty⟩ := matrixPairing_summable F V hV hY
  unfold matrixPairing
  have he (p q : I × A) : productCoeff E F p q * productCoeff X Y q p =
      (E p.1 q.1 * X q.1 p.1) * (F p.2 q.2 * Y q.2 p.2) := by unfold productCoeff; ring
  simp_rw [he, ← fun p : I × A =>
    tsum_mul_tsum_of_summable_norm (hsx p.1).norm (hsy p.2).norm]
  exact (tsum_mul_tsum_of_summable_norm htx.norm hty.norm).symm

private theorem tensorApply_product {I J A : Type} {T : Matrix I I ℂ → Matrix J J ℂ}
    (hT : IsTraceClassChannel T) {X : Matrix I I ℂ} (hX : IsTraceClass X) (Y : Matrix A A ℂ) :
    tensorApply T (productCoeff X Y) = productCoeff (T X) Y := by
  ext ⟨i,a⟩ ⟨j,b⟩
  have he : (fun u v => X u v * Y a b : Matrix I I ℂ) = Y a b • X := by
    ext u v
    change X u v * Y a b = Y a b * X u v
    exact mul_comm _ _
  change T (fun u v => X u v * Y a b) i j = T X i j * Y a b
  rw [he,hT.2.2.1 _ _ hX]
  exact mul_comm _ _

private theorem tensorApply_channel_finset_sum {I J A B : Type}
    {T : Matrix I I ℂ → Matrix J J ℂ} (hT : IsTraceClassChannel T)
    (s : Finset B) (M : B → Matrix (I × A) (I × A) ℂ)
    (hM : ∀ i ∈ s, IsTraceClass (M i)) :
    tensorApply T (∑ i ∈ s, M i) = ∑ i ∈ s, tensorApply T (M i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h : T 0 = 0 := by simpa using hT.2.2.1 0 0 traceClass_zero
    ext i j
    exact congrFun (congrFun h i.1) j.1
  | @insert i s hi ih =>
    have hrest (j : B) (hj : j ∈ s) := hM j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,
      tensorApply_channel_add hT (hM i (Finset.mem_insert_self _ _)) (traceClass_sum _ _ hrest),
      ih hrest]

private theorem matrixPairing_finset_sum {I B : Type} (E : Matrix I I ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I)
    (hU : ∀ (z : Hilbert I) (i : I), HasSum (fun j => E i j * z j) (U z i))
    (s : Finset B) (M : B → Matrix I I ℂ) (hM : ∀ i ∈ s, IsTraceClass (M i)) :
    matrixPairing E (∑ i ∈ s, M i) = ∑ i ∈ s, matrixPairing E (M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matrixPairing]
  | @insert i s hi ih =>
    have hrest (j : B) (hj : j ∈ s) := hM j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,
      matrixPairing_add E U hU (hM i (Finset.mem_insert_self _ _)) (traceClass_sum _ _ hrest),
      ih hrest]

private theorem matrixPairing_amplified_finite {I J A : Type}
    (T : Matrix I I ℂ → Matrix J J ℂ) (hT : IsTraceClassChannel T)
    (E : Matrix I I ℂ) (F : Matrix J J ℂ) (G : Matrix A A ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I) (V : Hilbert J →ₗᵢ[ℂ] Hilbert J)
    (W : Hilbert A →ₗᵢ[ℂ] Hilbert A)
    (UW : Hilbert (I × A) →ₗᵢ[ℂ] Hilbert (I × A))
    (VW : Hilbert (J × A) →ₗᵢ[ℂ] Hilbert (J × A))
    (hU : ∀ (z : Hilbert I) (i : I), HasSum (fun j => E i j * z j) (U z i))
    (hV : ∀ (z : Hilbert J) (i : J), HasSum (fun j => F i j * z j) (V z i))
    (hW : ∀ (z : Hilbert A) (i : A), HasSum (fun j => G i j * z j) (W z i))
    (hUW : ∀ (z : Hilbert (I × A)) (i : I × A), HasSum (fun j => productCoeff E G i j * z j) (UW z i))
    (hVW : ∀ (z : Hilbert (J × A)) (i : J × A), HasSum (fun j => productCoeff F G i j * z j) (VW z i))
    (c : ℂ) (h : ∀ Z, IsTraceClass Z → matrixPairing F (T Z) = c * matrixPairing E Z)
    {X : Matrix (I × A) (I × A) ℂ} (hX : IsTraceClass X) (s : Finset A)
    (hXsupport : ∀ i j : I × A, i.2 ∉ s ∨ j.2 ∉ s → X i j = 0) :
    matrixPairing (productCoeff F G) (tensorApply T X) = c * matrixPairing (productCoeff E G) X := by
  classical
  let B (a b : A) := X.submatrix (fun u => (u,a)) (fun v => (v,b))
  let M (a b : A) := productCoeff (B a b) (Matrix.single a b 1)
  let N (a b : A) := productCoeff (T (B a b)) (Matrix.single a b 1)
  have hB (a b : A) : IsTraceClass (B a b) :=
    traceClass_corner hX _ _ (fun _ _ h => congrArg Prod.fst h) (fun _ _ h => congrArg Prod.fst h)
  have hM (a b : A) : IsTraceClass (M a b) := traceClass_tensor (hB a b) (traceClass_single a b 1)
  have hN (a b : A) : IsTraceClass (N a b) := traceClass_tensor (hT.1 _ (hB a b)) (traceClass_single a b 1)
  have hXrep : X = ∑ a ∈ s, ∑ b ∈ s, M a b := by
    ext ⟨i,p⟩ ⟨j,q⟩
    simp only [Matrix.sum_apply, M, productCoeff, Matrix.single_apply]
    have he (a : A) : (∑ b ∈ s, B a b i j * (if a = p ∧ b = q then (1 : ℂ) else 0)) =
        if a = p ∧ q ∈ s then B a q i j else 0 := by
      by_cases hq : q ∈ s <;> by_cases ha : a = p <;>
      simp [hq,ha,Finset.sum_ite_eq']
    simp_rw [he]
    by_cases hp : p ∈ s <;> by_cases hq : q ∈ s
    · simp [hp,hq,Finset.sum_ite_eq',B]
    · simp [hq,hXsupport (i,p) (j,q) (Or.inr hq)]
    · simp [hp,hq,Finset.sum_ite_eq',hXsupport (i,p) (j,q) (Or.inl hp)]
    · simp [hq,hXsupport (i,p) (j,q) (Or.inl hp)]
  have hYrep : tensorApply T X = ∑ a ∈ s, ∑ b ∈ s, N a b := by
    rw [hXrep,tensorApply_channel_finset_sum hT s _ (fun a _ => traceClass_sum _ _ fun b _ => hM a b)]
    exact Finset.sum_congr rfl fun a _ => by
      rw [tensorApply_channel_finset_sum hT s _ (fun b _ => hM a b)]
      exact Finset.sum_congr rfl fun b _ => tensorApply_product hT (hB a b) _
  rw [hYrep, matrixPairing_finset_sum _ VW hVW s _ (fun a _ => traceClass_sum _ _ (fun b _ => hN a b))]
  conv_rhs =>
    rw [hXrep, matrixPairing_finset_sum _ UW hUW s _ (fun a _ => traceClass_sum _ _ (fun b _ => hM a b))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [matrixPairing_finset_sum _ VW hVW s _ (fun b _ => hN a b),
    matrixPairing_finset_sum _ UW hUW s _ (fun b _ => hM a b), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show N a b = productCoeff (T (B a b)) (Matrix.single a b 1) from rfl,
    show M a b = productCoeff (B a b) (Matrix.single a b 1) from rfl,
    matrixPairing_product _ _ V W hV hW (hT.1 _ (hB a b)) (traceClass_single a b 1),
    matrixPairing_product _ _ U W hU hW (hB a b) (traceClass_single a b 1),h _ (hB a b),mul_assoc]

/-- A bounded isometric test identity for a channel survives tensoring with the
identity on a countable reference and evaluating on an arbitrary joint state. -/
theorem matrixPairing_amplified_channel {I J A : Type} [Countable I] [Countable J] [Countable A]
    (T : Matrix I I ℂ → Matrix J J ℂ) (hT : IsTraceClassChannel T)
    (E : Matrix I I ℂ) (F : Matrix J J ℂ) (G : Matrix A A ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I) (V : Hilbert J →ₗᵢ[ℂ] Hilbert J)
    (W : Hilbert A →ₗᵢ[ℂ] Hilbert A)
    (UW : Hilbert (I × A) →ₗᵢ[ℂ] Hilbert (I × A))
    (VW : Hilbert (J × A) →ₗᵢ[ℂ] Hilbert (J × A))
    (hU : ∀ (z : Hilbert I) (i : I), HasSum (fun j => E i j * z j) (U z i))
    (hV : ∀ (z : Hilbert J) (i : J), HasSum (fun j => F i j * z j) (V z i))
    (hW : ∀ (z : Hilbert A) (i : A), HasSum (fun j => G i j * z j) (W z i))
    (hUW : ∀ (z : Hilbert (I × A)) (i : I × A), HasSum (fun j => productCoeff E G i j * z j) (UW z i))
    (hVW : ∀ (z : Hilbert (J × A)) (i : J × A), HasSum (fun j => productCoeff F G i j * z j) (VW z i))
    (c : ℂ) (h : ∀ Z, IsTraceClass Z → matrixPairing F (T Z) = c * matrixPairing E Z)
    (ρ : State (I × A)) :
    matrixPairing (productCoeff F G) (tensorApply T ρ.coefficients) =
      c * matrixPairing (productCoeff E G) ρ.coefficients := by
  classical
  let X := ρ.coefficients
  let ϕ := matrixPairing (productCoeff E G)
  let ψ := matrixPairing (productCoeff F G)
  let Φ : Matrix (I × A) (I × A) ℂ → Matrix (J × A) (J × A) ℂ := tensorApply T
  change ψ (Φ X) = c * ϕ X
  by_contra hn
  let r := ‖ψ (Φ X) - c * ϕ X‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  let ε := r / (‖c‖ + 1)
  have hε : 0 < ε := div_pos hr (by positivity)
  obtain ⟨s,D,H,hD,hH,hDp,hHp,hrep,ht⟩ := density_finite_corner_positive_error ρ.density ε hε
  let B := finiteFockCorner s X
  have hB : IsTraceClass B := traceClass_finiteFockCorner s ρ.density.1
  have hBp : IsPosOp B := positive_finiteFockCorner s ρ.density.2.1
  have hY := amplified_positive_trace hT hB hBp
  have hTD := amplified_positive_trace hT hD hDp
  have hTH := amplified_positive_trace hT hH hHp
  have hc : ψ (Φ B) = c * ϕ B := by
    refine matrixPairing_amplified_finite T hT E F G U V W UW VW hU hV hW hUW hVW c h hB (s.image Prod.snd) ?_
    intro i j hij
    change finiteFockCorner s X i j = 0
    rw [finiteFockCorner_apply,if_neg]
    exact fun ⟨hi,hj⟩ => hij.elim (fun H => H (Finset.mem_image_of_mem Prod.snd hi))
      (fun H => H (Finset.mem_image_of_mem Prod.snd hj))
  have hdiff : IsTraceClass (D-H) := traceClass_add hD (by simpa using traceClass_scalar (-1) hH)
  have htdiff : IsTraceClass (Φ D - Φ H) := traceClass_add hTD.1 (by simpa using traceClass_scalar (-1) hTH.1)
  have hx : ϕ X = ϕ B + (ϕ D - ϕ H) := by
    change X = B + (D-H) at hrep
    rw [hrep]
    exact (matrixPairing_add _ UW hUW hB hdiff).trans
      (congrArg (ϕ B + ·) (matrixPairing_sub _ UW hUW hD hH))
  have hy : ψ (Φ X) = ψ (Φ B) + (ψ (Φ D) - ψ (Φ H)) := by
    have hre : Φ X = Φ B + (Φ D - Φ H) := by
      change X = B + (D-H) at hrep
      simpa only [Φ,tensorApply_channel_add hT hB hdiff,tensorApply_channel_sub hT hD hH] using congrArg Φ hrep
    rw [hre]
    exact (matrixPairing_add _ VW hVW hY.1 htdiff).trans
      (congrArg (ψ (Φ B) + ·) (matrixPairing_sub _ VW hVW hTD.1 hTH.1))
  have hϕ : ‖ϕ D - ϕ H‖ ≤ realTrace D + realTrace H :=
    (norm_sub_le _ _).trans (add_le_add (matrixPairing_positive_norm_le _ UW hUW hD hDp)
      (matrixPairing_positive_norm_le _ UW hUW hH hHp))
  have hψ : ‖ψ (Φ D) - ψ (Φ H)‖ ≤ realTrace D + realTrace H := by
    rw [← hTD.2.2,← hTH.2.2]
    exact (norm_sub_le _ _).trans (add_le_add (matrixPairing_positive_norm_le _ VW hVW hTD.1 hTD.2.1)
      (matrixPairing_positive_norm_le _ VW hVW hTH.1 hTH.2.1))
  have heq : ψ (Φ X) - c * ϕ X = (ψ (Φ D) - ψ (Φ H)) - c * (ϕ D - ϕ H) := by
    rw [hx,hy,hc]
    ring
  have cmp : r ≤ (‖c‖ + 1) * (realTrace D + realTrace H) := calc
    r = ‖(ψ (Φ D) - ψ (Φ H)) - c * (ϕ D - ϕ H)‖ := congrArg norm heq
    _ ≤ ‖ψ (Φ D) - ψ (Φ H)‖ + ‖c‖ * ‖ϕ D - ϕ H‖ := by simpa [norm_mul] using norm_sub_le (ψ (Φ D) - ψ (Φ H)) (c * (ϕ D - ϕ H))
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hϕ (norm_nonneg c)]
  have hlt := (lt_div_iff₀ (show 0 < ‖c‖ + 1 by positivity)).mp ht
  rw [mul_comm] at hlt
  exact (not_lt_of_ge cmp) hlt

end GaussRepeaterNoGo.ReferenceVerification

open Matrix
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33
  (IsTraceClass IsDensity State tensorApply productCoeff)
open QAlgorithms.Papers.Independent.Support50.P14
  (OscillatorKernel oscillatorCharacteristic oscillatorWeylKernel)

namespace GaussRepeaterNoGo.ReferenceVerification

structure WeylKernelAction (I : Type) [Fintype I] where
  apply : (I × Fin 2 → ℝ) → Hilbert (Occupation I) →ₗᵢ[ℂ] Hilbert (Occupation I)
  row : ∀ (ξ : I × Fin 2 → ℝ) (z : Hilbert (Occupation I)) (i : Occupation I),
    HasSum (fun j => oscillatorWeylKernel ξ i j * z j) (apply ξ z i)
  conjugate : ∀ (ξ : I × Fin 2 → ℝ) (i j : Occupation I),
    star (oscillatorWeylKernel (-ξ) i j) = oscillatorWeylKernel ξ j i
  inverse : ∀ (ξ : I × Fin 2 → ℝ) (z : Hilbert (Occupation I)), apply ξ (apply (-ξ) z) = z

open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)

private noncomputable def oscillatorAmp {I : Type} (ξ : I × Fin 2 → ℝ) (i : I) : ℂ :=
  (-(ξ (i,1) : ℂ) + Complex.I * (ξ (i,0) : ℂ)) / (Real.sqrt 2 : ℂ)

/-- Displacement matrix multiplication and the vacuum identity supply the
Weyl action used for the characteristic pairing of arbitrary kernels. -/
theorem nonempty_weyl_kernel_action {I : Type} [Fintype I]
    (hStar : ∀ z u v, displacementMatrix (-z) u v = star (displacementMatrix z v u))
    (hZero : ∀ u v, displacementMatrix 0 u v = if u = v then 1 else 0)
    (hMul : ∀ (a b : I → ℂ) (u v : Occupation I),
      HasSum (fun w => productDisplacement a u w * productDisplacement b w v)
        (∏ j, Complex.exp ((a j * star (b j) - star (a j) * b j) / 2) *
          displacementMatrix (a j + b j) (u j) (v j))) :
    Nonempty (WeylKernelAction I) := by
  classical
  obtain ⟨W,hW,hW0,hWW⟩ := product_displacement_weyl_action_core hStar hZero hMul
  have hneg (ξ : I × Fin 2 → ℝ) : oscillatorAmp (-ξ) = - oscillatorAmp ξ := by
    ext i
    simp only [oscillatorAmp, Pi.neg_apply, Complex.ofReal_neg, neg_neg]
    ring
  refine ⟨⟨fun ξ => W (oscillatorAmp ξ),fun ξ => hW (oscillatorAmp ξ),?_,?_⟩⟩
  · intro ξ i j
    change star (productDisplacement (oscillatorAmp (-ξ)) i j) = productDisplacement (oscillatorAmp ξ) j i
    rw [hneg]
    unfold productDisplacement
    simp only [star_prod,Pi.neg_apply,hStar,star_star]
  · intro ξ z
    rw [hneg,hWW (oscillatorAmp ξ) (-oscillatorAmp ξ) z,add_neg_cancel,hW0]
    have hp : displacementPhase (oscillatorAmp ξ) (-oscillatorAmp ξ) = 1 := by
      unfold displacementPhase
      apply Finset.prod_eq_one
      intro j _
      rw [Pi.neg_apply,star_neg]
      convert Complex.exp_zero using 2
      ring
    simp [hp]

private theorem oscillator_pairing_eq {I : Type} [Fintype I] (W : WeylKernelAction I)
    (ξ : I × Fin 2 → ℝ) {X : OscillatorKernel I} (hX : IsTraceClass X) :
    oscillatorCharacteristic X ξ = matrixPairing (oscillatorWeylKernel ξ) X :=
  matrixPairing_reverse _ _ (W.apply ξ) (W.apply (-ξ)) (W.row ξ) (W.row (-ξ))
    (W.conjugate ξ) (W.inverse ξ) hX

private def disjointPhase {I A : Type} (ξ : I × Fin 2 → ℝ) (η : A × Fin 2 → ℝ) :
    (I ⊕ A) × Fin 2 → ℝ :=
  fun p => Sum.elim (fun i => ξ (i,p.2)) (fun a => η (a,p.2)) p.1

private theorem oscillator_pairing_disjoint {I A : Type} [Fintype I] [Fintype A]
    (ξ : I × Fin 2 → ℝ) (η : A × Fin 2 → ℝ) (X : Matrix (Occupation I × Occupation A) (Occupation I × Occupation A) ℂ) :
    matrixPairing (productCoeff (oscillatorWeylKernel ξ) (oscillatorWeylKernel η)) X =
    matrixPairing (oscillatorWeylKernel (disjointPhase ξ η))
      (X.submatrix (Equiv.sumArrowEquivProdArrow I A ℕ) (Equiv.sumArrowEquivProdArrow I A ℕ)) := by
  let e : Occupation (I ⊕ A) ≃ Occupation I × Occupation A := Equiv.sumArrowEquivProdArrow I A ℕ
  have h (u v : Occupation (I ⊕ A)) : oscillatorWeylKernel (disjointPhase ξ η) u v =
      productCoeff (oscillatorWeylKernel ξ) (oscillatorWeylKernel η) (e u) (e v) := by
    unfold oscillatorWeylKernel
    rw [Fintype.prod_sum_type]
    rfl
  unfold matrixPairing
  simp_rw [h, Matrix.submatrix_apply]
  let Q := productCoeff (oscillatorWeylKernel ξ) (oscillatorWeylKernel η)
  change (∑' p, ∑' q, Q p q * X q p) =
    ∑' u : Occupation (I ⊕ A), ∑' v : Occupation (I ⊕ A), Q (e u) (e v) * X (e v) (e u)
  calc
    _ = ∑' u : Occupation (I ⊕ A), ∑' q, Q (e u) q * X q (e u) :=
      (e.tsum_eq (fun p => ∑' q, Q p q * X q p)).symm
    _ = _ := tsum_congr (fun u => (e.tsum_eq (fun q => Q (e u) q * X q (e u))).symm)


/-- The Weyl characteristic law of a Gaussian channel extends to arbitrary joint
Fock densities with a reference on which the channel acts trivially. -/
theorem gaussian_characteristic_with_reference {I J A : Type} [Fintype I] [Fintype J] [Fintype A]
    (WI : WeylKernelAction I) (WJ : WeylKernelAction J) (WA : WeylKernelAction A)
    (WIA : WeylKernelAction (I ⊕ A)) (WJA : WeylKernelAction (J ⊕ A))
    (L : Matrix (J × Fin 2) (I × Fin 2) ℝ) (B : Matrix (J × Fin 2) (J × Fin 2) ℝ)
    (d : J × Fin 2 → ℝ) (T : OscillatorKernel I → OscillatorKernel J)
    (hT : IsGaussianChannel L B d T) (ρ : State (Occupation I × Occupation A))
    (ξ : J × Fin 2 → ℝ) (η : A × Fin 2 → ℝ) :
    let eI := Equiv.sumArrowEquivProdArrow I A ℕ
    let eJ := Equiv.sumArrowEquivProdArrow J A ℕ
    oscillatorCharacteristic ((tensorApply T ρ.coefficients).submatrix eJ eJ) (disjointPhase ξ η) =
      oscillatorCharacteristic (ρ.coefficients.submatrix eI eI) (disjointPhase (L.transpose *ᵥ ξ) η) *
      Complex.exp (-(1 / 4 : ℂ) * ((ξ ⬝ᵥ B.mulVec ξ : ℝ) : ℂ) + Complex.I * ((d ⬝ᵥ ξ : ℝ) : ℂ)) := by
  dsimp only
  let eI := Equiv.sumArrowEquivProdArrow I A ℕ
  let eJ := Equiv.sumArrowEquivProdArrow J A ℕ
  let υ := L.transpose *ᵥ ξ
  let c := Complex.exp (-(1 / 4 : ℂ) * ((ξ ⬝ᵥ B.mulVec ξ : ℝ) : ℂ) + Complex.I * ((d ⬝ᵥ ξ : ℝ) : ℂ))
  let X := ρ.coefficients
  let Y := tensorApply T X
  have hY := traceClassChannel_map_density_countable_ancilla T hT.1 ρ
  have hX' : IsTraceClass (X.submatrix eI eI) := traceClass_corner ρ.density.1 _ _ eI.injective eI.injective
  have hY' : IsTraceClass (Y.submatrix eJ eJ) := traceClass_corner hY.1 _ _ eJ.injective eJ.injective
  change oscillatorCharacteristic (Y.submatrix eJ eJ) (disjointPhase ξ η) =
    oscillatorCharacteristic (X.submatrix eI eI) (disjointPhase υ η) * c
  rw [oscillator_pairing_eq WJA _ hY', oscillator_pairing_eq WIA _ hX',
    ← oscillator_pairing_disjoint ξ η Y, ← oscillator_pairing_disjoint υ η X,mul_comm _ c]
  obtain ⟨U,hU⟩ := product_kernel_isometry _ _ (WI.apply υ) (WA.apply η) (WI.row υ) (WA.row η)
  obtain ⟨V,hV⟩ := product_kernel_isometry _ _ (WJ.apply ξ) (WA.apply η) (WJ.row ξ) (WA.row η)
  refine matrixPairing_amplified_channel T hT.1 _ _ _ _ _ _ U V
    (WI.row υ) (WJ.row ξ) (WA.row η) hU hV c (fun Z hZ => ?_) ρ
  rw [← oscillator_pairing_eq WJ _ (hT.1.1 Z hZ), ← oscillator_pairing_eq WI _ hZ, hT.2 Z hZ ξ, mul_comm]

end GaussRepeaterNoGo.ReferenceVerification

namespace GaussRepeaterNoGo

private theorem referenceWeylAction (I : Type) [Fintype I] :
    Nonempty (ReferenceVerification.WeylKernelAction I) := by
  classical
  refine ReferenceVerification.nonempty_weyl_kernel_action ?_ ?_ ?_
  · intro z u v
    exact (BosonicLearn.displacementMatrix_unitary z u v).1
  · intro u v
    exact (BosonicLearn.displacementMatrix_unitary 0 u v).2.1
  · intro a b u v
    exact (BosonicLearn.displacementMatrix_prod_mul a b u v).2

theorem _root_.solution {I J A : Type} [Fintype I] [Fintype J] [Fintype A]
    (L : Matrix (J × Fin 2) (I × Fin 2) ℝ) (B : Matrix (J × Fin 2) (J × Fin 2) ℝ)
    (d : J × Fin 2 → ℝ) (T : OscillatorKernel I → OscillatorKernel J)
    (hT : IsGaussianChannel L B d T) (ρ : State (Occupation I × Occupation A))
    (ξ : J × Fin 2 → ℝ) (η : A × Fin 2 → ℝ) :
    let eI := Equiv.sumArrowEquivProdArrow I A ℕ
    let eJ := Equiv.sumArrowEquivProdArrow J A ℕ
    oscillatorCharacteristic ((tensorApply T ρ.coefficients).submatrix eJ eJ)
        (fun p => Sum.elim (fun j => ξ (j,p.2)) (fun a => η (a,p.2)) p.1) =
      oscillatorCharacteristic (ρ.coefficients.submatrix eI eI)
        (fun p => Sum.elim (fun i => (L.transpose *ᵥ ξ) (i,p.2)) (fun a => η (a,p.2)) p.1) *
      Complex.exp (-(1 / 4 : ℂ) * ((ξ ⬝ᵥ B.mulVec ξ : ℝ) : ℂ) + Complex.I * ((d ⬝ᵥ ξ : ℝ) : ℂ)) := by
  obtain ⟨WI⟩ := referenceWeylAction I
  obtain ⟨WJ⟩ := referenceWeylAction J
  obtain ⟨WA⟩ := referenceWeylAction A
  obtain ⟨WIA⟩ := referenceWeylAction (I ⊕ A)
  obtain ⟨WJA⟩ := referenceWeylAction (J ⊕ A)
  exact ReferenceVerification.gaussian_characteristic_with_reference WI WJ WA WIA WJA L B d T hT ρ ξ η

end GaussRepeaterNoGo
