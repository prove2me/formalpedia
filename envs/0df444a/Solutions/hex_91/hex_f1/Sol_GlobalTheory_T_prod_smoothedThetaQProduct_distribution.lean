-- Prove2me | solution 1 for GlobalTheory.T.prod_smoothedThetaQProduct_distribution
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:39:57.918859+00:00
-- url     : https://prove2.me/submissions/df20132a-31b9-4510-9476-6b2fb3daefdf

import Mathlib
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProdSmoothedThetaQProductDistribution
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_8d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProdSmoothedThetaQProductDistributionStatement
import Theorems.hex_2c.hex_e6.Thm_GlobalTheory_Sieg_prod_cth_mul_pow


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (c m : ℕ) (Q t : ℂ), 1 < c → Nat.Coprime c 6 → 0 < m → Nat.Coprime c m → ‖Q‖ < 1 → Q ≠ 0 → t ≠ 0 → (∀ n : ℤ, Q ^ n * t ^ c ≠ 1) → ∏ j ∈ Finset.range m, cth c (Q ^ m) (t * Q ^ j) = cth c Q t := by
  first | exact @GlobalTheory.Sieg.prod_cth_mul_pow | exact GlobalTheory.Sieg.prod_cth_mul_pow | (intros; apply GlobalTheory.Sieg.prod_cth_mul_pow <;> assumption)
end _root_.GlobalTheory.T
