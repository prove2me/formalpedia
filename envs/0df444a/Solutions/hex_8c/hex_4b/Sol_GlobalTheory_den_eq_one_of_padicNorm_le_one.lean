-- Prove2me | solution 1 for GlobalTheory.den_eq_one_of_padicNorm_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:41:06.792931+00:00
-- url     : https://prove2.me/submissions/08451940-09b7-475f-9523-952535fcbf65

import Mathlib
import Definitions.hex_47.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ClosedBallValuationSubringToSubring
import Definitions.hex_85.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralityFromPadicNormBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Polynomial
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (c : ℚ)
    (h : ∀ q : ℕ, q.Prime → padicNorm q c ≤ 1) : c.den = 1 := by
  by_contra hne
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
  haveI := Fact.mk hq
  have hc : c ≠ 0 := by
    rintro rfl; simp at hne
  have h1 := h q hq
  rw [padicNorm.eq_zpow_of_nonzero hc] at h1
  have hv : 0 ≤ padicValRat q c := by
    by_contra hlt
    push_neg at hlt
    have hq1 : (1 : ℚ) < q := by exact_mod_cast hq.one_lt
    have : (1 : ℚ) < (q : ℚ) ^ (-padicValRat q c) := one_lt_zpow₀ hq1 (by omega)
    linarith
  have hden : 1 ≤ padicValNat q c.den :=
    one_le_padicValNat_of_dvd c.den_nz hqd
  have hnum : padicValInt q c.num = 0 := by
    apply padicValInt.eq_zero_of_not_dvd
    intro hdvd
    have hcop := c.reduced
    have : q ∣ Nat.gcd c.num.natAbs c.den :=
      Nat.dvd_gcd (Int.natCast_dvd.mp hdvd) hqd
    rw [hcop] at this
    exact hq.one_lt.ne' (Nat.dvd_one.mp this)
  unfold padicValRat at hv
  omega
end GlobalTheory
