-- Prove2me | solution 1 for GlobalTheory.cayley_mem_symplecticGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:37:13.474822+00:00
-- url     : https://prove2.me/submissions/05bf9ad3-6d9c-4261-84dc-5ae8b730759b

import Mathlib
import Definitions.hex_62.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatDetNeZeroOfSymplectic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory
variable {l : Type} [Fintype l] [DecidableEq l]
namespace GlobalTheory
theorem _root_.solution (X : Matrix (l ⊕ l) (l ⊕ l) ℝ)
    (hX : Xᵀ * J l ℝ + J l ℝ * X = 0) (hd : (1 + X).det ≠ 0) :
    (1 - X) * (1 + X)⁻¹ ∈ symplecticGroup l ℝ := by
  have hu : IsUnit (1 + X).det := isUnit_iff_ne_zero.2 hd
  rw [SymplecticGroup.mem_iff']
  have h1 : (1 - X)ᵀ * J l ℝ * (1 - X) = (1 + X)ᵀ * J l ℝ * (1 + X) := by
    have e : Xᵀ * J l ℝ = - (J l ℝ * X) := eq_neg_of_add_eq_zero_left hX
    simp only [transpose_sub, transpose_add, transpose_one, sub_mul, add_mul, mul_sub, mul_add,
      one_mul, mul_one, e]
    abel
  have h2 : (1 + X) * (1 + X)⁻¹ = 1 := mul_nonsing_inv _ hu
  calc ((1 - X) * (1 + X)⁻¹)ᵀ * J l ℝ * ((1 - X) * (1 + X)⁻¹)
      = ((1 + X)⁻¹)ᵀ * ((1 - X)ᵀ * J l ℝ * (1 - X)) * (1 + X)⁻¹ := by
        simp only [transpose_mul, Matrix.mul_assoc]
    _ = ((1 + X) * (1 + X)⁻¹)ᵀ * J l ℝ * ((1 + X) * (1 + X)⁻¹) := by
        rw [h1]; simp only [transpose_mul, Matrix.mul_assoc]
    _ = J l ℝ := by rw [h2]; simp
end GlobalTheory
