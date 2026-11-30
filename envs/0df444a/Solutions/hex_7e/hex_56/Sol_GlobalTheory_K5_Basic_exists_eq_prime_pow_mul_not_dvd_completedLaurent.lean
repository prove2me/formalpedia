-- Prove2me | solution 1 for GlobalTheory.K5.Basic.exists_eq_prime_pow_mul_not_dvd_completedLaurent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:02:43.32781+00:00
-- url     : https://prove2.me/submissions/6a04e8bc-bcab-461e-906e-1cfcbe75cb38

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_19.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEqPrimePowMulNotDvdCompletedLaurent
import Theorems.hex_3c.hex_7e.Thm_GlobalTheory_K5_Basic_exists_not_prime_pow_dvd_completedLaurent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.Basic
namespace GlobalTheory.K5.Basic
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime], ∀ x : O0 p, x ≠ 0 →
    ∃ (k : ℕ) (y : O0 p), x = (p : O0 p) ^ k * y ∧ ¬ (p : O0 p) ∣ y := by
  intro p _ x hx
  obtain ⟨a, ha⟩ := exists_not_prime_pow_dvd_completedLaurent p x hx
  have hfin : FiniteMultiplicity (p : O0 p) x :=
    ⟨a, fun h => ha ((pow_dvd_pow _ (Nat.le_succ a)).trans h)⟩
  obtain ⟨y, hy, hnd⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  exact ⟨_, y, hy, hnd⟩
end GlobalTheory.K5.Basic
