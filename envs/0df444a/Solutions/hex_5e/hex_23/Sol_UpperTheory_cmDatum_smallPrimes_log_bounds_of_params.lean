-- Prove2me | solution 1 for UpperTheory.cmDatum_smallPrimes_log_bounds_of_params
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:38:42.983798+00:00
-- url     : https://prove2.me/submissions/04c56254-e9b9-4f54-95f0-0762c5933a9f

import Mathlib
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_d4.hex_85.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_SlopeTestRemainingChoices
import Definitions.hex_c4.hex_43.Def_Development_AutomorphicArithmetic_CMTraceForms_SumLogPrimeFactorsMulTwoAddLogbLe
import Definitions.hex_97.hex_71.Def_Development_AutomorphicArithmetic_CMTraceForms_CmDatumSmallPrimesLogBoundsOfParams
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
import Theorems.hex_a8.hex_0a.Thm_UpperTheory_sum_log_primeFactors_mul_two_add_logb_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.HC
namespace UpperTheory
theorem _root_.solution :
    ∀ (D : D7) (L : SizeData₂ D), ParameterChoice' D L →
      (∑ p ∈ D.host.small, Real.log (p : ℝ)) * (2 + Real.logb 2 D.host.QS) ≤ 11 * L.sc.L ∧ Real.log D.host.QS ≤ L.sc.x ^ (L.sc.eps / 4) := by
  intro D L P
  have hx : 0 < L.sc.x := lt_trans one_pos L.sc.one_lt_alt
  have hy : 1 ≤ L.sc.x ^ (L.sc.eps / 4) :=
    Real.one_le_rpow L.sc.one_lt_alt.le (by have := L.sc.eps_pos; positivity)
  have hQ0 : 0 < D.host.QS := D.host.QS_pos
  have hQn : D.host.QS ≤ D.R.n ^ 2 := D.host.QS_le
  have hnN : D.R.n ≤ D.R.N D.R.m := by
    have := D.R.f_le_k
    unfold Ranks.n Ranks.N
    omega
  have hm : (1 : ℝ) ≤ (D.R.m : ℝ) ^ 10 := by
    have : (1 : ℝ) ≤ D.R.m := by exact_mod_cast (le_trans one_le_two D.R.two_le_m)
    exact one_le_pow₀ this
  have hN : (D.R.n : ℝ) ≤ (D.s.Del : ℝ) := by
    have h1 : (D.R.n : ℝ) ≤ (D.R.N D.R.m : ℝ) := by exact_mod_cast hnN
    have h2 := P.Del_ge.2.2.2
    have h3 : (D.R.N D.R.m : ℝ) ≤ (D.R.N D.R.m : ℝ) * (D.R.m : ℝ) ^ 10 :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) hm
    linarith
  have hn0 : (0 : ℝ) < D.R.n := by
    have : 0 < D.R.n := by
      rcases Nat.eq_zero_or_pos D.R.n with h | h
      · rw [h] at hQn; omega
      · exact h
    exact_mod_cast this
  have hlog : Real.log D.host.QS ≤ L.sc.x ^ (L.sc.eps / 4) := by
    have h1 : Real.log D.host.QS ≤ Real.log ((D.R.n : ℝ) ^ 2) :=
      Real.log_le_log (by exact_mod_cast hQ0) (by exact_mod_cast hQn)
    rw [Real.log_pow] at h1
    have h2 := Real.log_le_log hn0 hN
    have h3 := P.logDel
    push_cast at h1
    linarith
  refine ⟨?_, hlog⟩
  have h4 : (L.sc.x ^ (L.sc.eps / 4)) ^ 4 = L.sc.L := by
    unfold Scale.L
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    congr 1
    push_cast
    ring
  have := UpperTheory.sum_log_primeFactors_mul_two_add_logb_le D.host.QS _ hQ0.ne' hy hlog
  rw [h4] at this
  exact this
end UpperTheory
