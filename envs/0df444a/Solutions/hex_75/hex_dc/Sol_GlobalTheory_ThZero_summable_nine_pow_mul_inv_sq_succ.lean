-- Prove2me | solution 1 for GlobalTheory.ThZero.summable_nine_pow_mul_inv_sq_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:23:55.361454+00:00
-- url     : https://prove2.me/submissions/8fd8932f-cbd6-4a39-bc1e-a29e4b8433fb

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_69.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaProductSiegelEqZeroIffLattice
import Theorems.hex_cf.hex_56.Thm_GlobalTheory_ThZero_norm_ee_lt_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam
open GlobalTheory GlobalTheory.ThZero
namespace GlobalTheory.ThZero
theorem _root_.solution (τ : ℍ) (c : ℂ) : Summable fun n : ℕ => ‖-(ee (τ : ℂ) ^ (n + 1) * c)‖ := by
  have h := summable_geometric_of_lt_one (norm_nonneg _) (norm_ee_lt_one τ)
  refine (h.mul_right (‖ee (τ : ℂ)‖ * ‖c‖)).congr fun n => ?_
  simp only [norm_neg, norm_mul, norm_pow, pow_succ]
  ring
end GlobalTheory.ThZero
