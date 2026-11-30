-- Prove2me | solution 1 for GlobalTheory.T.smoothedThetaQProduct_distribution_relation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:30:40.548453+00:00
-- url     : https://prove2.me/submissions/5d8af694-caf1-4f2e-a157-fca3d905d681

import Mathlib
import Definitions.hex_87.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedThetaQProductDistributionRelation
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_24.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedThetaQProductDistributionRelationStatement
import Theorems.hex_5f.hex_bf.Thm_GlobalTheory_Sieg_prod_cth_mul_ee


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
theorem _root_.solution : ∀ (c m : ℕ) (q t : ℂ), 1 < c → Nat.Coprime c 6 → 0 < m → Nat.Coprime c m → ‖q‖ < 1 → q ≠ 0 → t ≠ 0 → (∀ n : ℤ, q ^ n * t ^ (c * m) ≠ 1) → ∏ j ∈ Finset.range m, cth c q (t * ee ((j : ℂ) / m)) = cth c (q ^ m) (t ^ m) := by
  first | exact @GlobalTheory.Sieg.prod_cth_mul_ee | exact GlobalTheory.Sieg.prod_cth_mul_ee | (intros; apply GlobalTheory.Sieg.prod_cth_mul_ee <;> assumption)
end _root_.GlobalTheory.T
