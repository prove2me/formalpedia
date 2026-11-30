-- Prove2me | solution 1 for P2M_GlobalTheory_T_card_divisors_sq_le_two_mul__11f301d888b1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:24:16.654269+00:00
-- url     : https://prove2.me/submissions/dfaa725b-fb5a-4085-b960-793a67b212e3

import Mathlib
import Definitions.hex_7f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardDivisorsSqLeTwoMul
import Mathlib
import Definitions.hex_b7.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardDivisorsSqLeTwoMulStatement
import Theorems.hex_b9.hex_d3.Thm_GlobalTheory_CompanionTheory_DivisorCount_card_divisors_sq_le_two_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ n : ℕ, (((n ^ 2).divisors.card : ℕ) : ℝ) ≤ 2 * n := by
  first | exact @GlobalTheory.CompanionTheory.DivisorCount.card_divisors_sq_le_two_mul | exact GlobalTheory.CompanionTheory.DivisorCount.card_divisors_sq_le_two_mul | (intros; apply GlobalTheory.CompanionTheory.DivisorCount.card_divisors_sq_le_two_mul <;> assumption)
end _root_.GlobalTheory.T
