-- Prove2me | solution 1 for GlobalTheory.LadicDenom.not_dvd_den_of_norm_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:51:56.402576+00:00
-- url     : https://prove2.me/submissions/a437436c-40c7-4807-8bd1-1b94ef94a3e3

import Mathlib
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_0d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerIntegralValuationLowerBoundIffForallEmbeddi
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal Polynomial IntermediateField
open GlobalTheory GlobalTheory.LadicDenom
namespace GlobalTheory.LadicDenom
theorem _root_.solution (l : ℕ) [hl : Fact l.Prime] (q : ℚ) (h : ‖(q : ℚ_[l])‖ ≤ 1) : ¬ l ∣ q.den := by
  intro hd
  have hnum : ‖(q.num : ℚ_[l])‖ = 1 := by
    have hc : l.Coprime q.num.natAbs := (Nat.Prime.coprime_iff_not_dvd hl.out).2 fun hn =>
      hl.out.one_lt.ne' (Nat.eq_one_of_dvd_coprimes q.reduced hn hd)
    rcases Int.natAbs_eq q.num with e | e
    · rw [e, Int.cast_natCast]; exact Padic.norm_natCast_eq_one_iff.2 hc
    · rw [e, Int.cast_neg, Int.cast_natCast, norm_neg]; exact Padic.norm_natCast_eq_one_iff.2 hc
  have hden : ‖(q.den : ℚ_[l])‖ < 1 := by
    refine lt_of_le_of_ne ?_ fun e => ?_
    · exact_mod_cast Padic.norm_int_le_one (q.den : ℤ)
    · have := Padic.norm_natCast_eq_one_iff.1 e
      exact hl.out.one_lt.ne' (Nat.Coprime.eq_one_of_dvd this hd)
  have e : (q : ℚ_[l]) * (q.den : ℚ_[l]) = q.num := by exact_mod_cast Rat.mul_den_eq_num q
  have e2 := congrArg norm e
  rw [norm_mul, hnum] at e2
  have : ‖(q : ℚ_[l])‖ * ‖(q.den : ℚ_[l])‖ < 1 :=
    (mul_le_of_le_one_left (norm_nonneg _) h).trans_lt hden
  exact this.ne e2
end GlobalTheory.LadicDenom
