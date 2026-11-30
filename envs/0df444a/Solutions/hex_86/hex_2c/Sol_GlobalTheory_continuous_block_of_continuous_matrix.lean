-- Prove2me | solution 1 for GlobalTheory.continuous_block_of_continuous_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:50:10.823511+00:00
-- url     : https://prove2.me/submissions/4c7eb7c7-858b-45a8-95cc-08b24cfeb021

import Mathlib
import Definitions.hex_91.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockDecompositionFractionField
import Theorems.hex_26.hex_45.Thm_GlobalTheory_continuous_of_continuous_mul_left_adic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ {O Γ : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O] [IsTopologicalRing O], IsAdic (IsLocalRing.maximalIdeal O) → ∀ [TopologicalSpace Γ] {n r t : ℕ} (M : Γ → Matrix (Fin n) (Fin n) O) (P : Γ → Matrix (Fin r) (Fin r) O) (e : (Fin n → FractionRing O) ≃ₗ[FractionRing O] ((Fin r → FractionRing O) × (Fin t → FractionRing O))), Continuous M → (∀ g v, (e (((M g).map (algebraMap O (FractionRing O))).mulVec v)).1 = ((P g).map (algebraMap O (FractionRing O))).mulVec (e v).1) → Continuous P := by
  intro O Γ _ _ _ _ _ h _ n r t M P e hM hP
  refine continuous_matrix fun i j => ?_
  let v : Fin n → FractionRing O := e.symm (Pi.single j 1, 0)
  let w : Fin n → FractionRing O := fun k => (e (Pi.single k 1)).1 i
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors O) v
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors O) w
  choose v' hv' using hb
  choose w' hw' using hc
  have hφ : ∀ x : Fin n → FractionRing O, (e x).1 i = ∑ k, x k * w k := by
    intro x
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp [map_sum, Prod.fst_sum, Finset.sum_apply, w]
  have key : ∀ g, ((b : O) * (c : O)) * P g i j = ∑ k, (∑ l, M g k l * v' l) * w' k := by
    intro g
    apply IsFractionRing.injective O (FractionRing O)
    have h1 := congrFun (hP g v) i
    rw [hφ] at h1
    simp only [v, LinearEquiv.apply_symm_apply, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.map_apply] at h1
    simp only [map_mul, map_sum, hv', hw', ← h1, Algebra.smul_def, Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [v]
    ring
  refine continuous_of_continuous_mul_left_adic h
    (mul_ne_zero (nonZeroDivisors.coe_ne_zero b) (nonZeroDivisors.coe_ne_zero c)) _ ?_
  simp only [key]
  fun_prop
end GlobalTheory
