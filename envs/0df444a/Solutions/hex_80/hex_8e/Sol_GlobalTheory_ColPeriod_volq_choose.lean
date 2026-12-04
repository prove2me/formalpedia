-- Prove2me | solution 1 for GlobalTheory.ColPeriod.volq_choose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:02:34.402685+00:00
-- url     : https://prove2.me/submissions/220458c5-9c23-4204-86cb-476c74fce683

import Mathlib
import Definitions.hex_fd.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetOpIntegral
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_60.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_VolqExistsPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColPeriod
open NumberField IsDedekindDomain Formalism.L2.Col GlobalTheory.TopStep
namespace GlobalTheory.ColPeriod
theorem _root_.solution {q : ℕ} (hq : q.Prime) (a c i : ℕ) (h0 : i ≠ 0) (hi : i ≤ c) : q ^ a ∣ (q ^ (a + c)).choose i := by
  by_cases h : i ≤ q ^ (a + c)
  · have h1 := Nat.factorization_choose_prime_pow_add_factorization hq h h0
    have h2 := Nat.factorization_lt q h0
    rw [hq.pow_dvd_iff_le_factorization (Nat.choose_pos h).ne']
    omega
  · rw [Nat.choose_eq_zero_of_lt (not_le.1 h)]
    exact dvd_zero _
end GlobalTheory.ColPeriod
