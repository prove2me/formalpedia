-- Prove2me | solution 1 for GlobalTheory.T.exists_pow_div_prime_zpow_integralClosure_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:07:22.332596+00:00
-- url     : https://prove2.me/submissions/d7683894-526a-400d-9555-c90cdf32a5bf

import Mathlib
import Definitions.hex_a8.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowDivPrimeZpowIntegralClosureUnit
import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_05.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowDivPrimeZpowIntegralClosureUnitStatement
import Theorems.hex_29.hex_ce.Thm_GlobalTheory_K5_exists_pow_div_p_zpow_isInt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω →
  ∀ x : Ω, x ≠ 0 → ∃ (a : ℤ) (b : ℕ), 0 < b ∧ IsInt p (x ^ b / (p : Ω) ^ a) ∧
    IsInt p ((p : Ω) ^ a / x ^ b) := by
  first | exact @GlobalTheory.K5.exists_pow_div_p_zpow_isInt | exact GlobalTheory.K5.exists_pow_div_p_zpow_isInt | (intros; apply GlobalTheory.K5.exists_pow_div_p_zpow_isInt <;> assumption)
end _root_.GlobalTheory.T
