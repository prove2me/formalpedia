-- Prove2me | solution 1 for GlobalTheory.T.add_mul_le_of_pow_le_of_large
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:10:40.48548+00:00
-- url     : https://prove2.me/submissions/912f2c31-1d6d-419d-81a2-2b429dd6e7eb

import Mathlib
import Definitions.hex_06.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddMulLeOfPowLeOfLarge
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_6e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddMulLeOfPowLeOfLargeStatement
import Theorems.hex_0f.hex_a0.Thm_GlobalTheory_VSubArith_add_mul_le_of_pow_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p L m : ℕ), 2 ≤ p → ∃ M0 : ℕ, ∀ n v : ℕ, M0 ≤ n → p ^ v ≤ n → (v + m) * L ≤ n := by
  first | exact @GlobalTheory.VSubArith.add_mul_le_of_pow_le | exact GlobalTheory.VSubArith.add_mul_le_of_pow_le | (intros; apply GlobalTheory.VSubArith.add_mul_le_of_pow_le <;> assumption)
end _root_.GlobalTheory.T
