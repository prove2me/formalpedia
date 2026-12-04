-- Prove2me | solution 1 for Formalism.L2.DIV.embeddingForces_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:05:36.874024+00:00
-- url     : https://prove2.me/submissions/625dfc5f-84cb-42f1-a69a-5b20b5fffab5

import Definitions.hex_82.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_EmbExists
import Definitions.hex_8f.hex_d2.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetBoundsProofs_NormInvNatCastLeOfDvd
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_4e.hex_f0.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_VwEqZeroOfNotMem
import Definitions.hex_c6.hex_fe.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetBoundsProofs_NormEqOneOfNotMem
import Theorems.hex_34.hex_79.Thm_Formalism_L2_DIV_EmbeddingLemmas_cNat
import Theorems.hex_45.hex_6b.Thm_Formalism_DivisionValues_ValuationZeroReduction_vw_eq_zero_of_not_mem
import Theorems.hex_1e.hex_03.Thm_Formalism_DworkPowerSeriesWeights_norm_l_lt_one
import Theorems.hex_60.hex_f7.Thm_Formalism_EigenvalueLevelCeiling_ramBasic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped BigOperators
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.DworkPowerSeriesWeights
namespace Formalism.L2.DIV
theorem _root_.solution : EmbForces := by
  intro K _ _ _ w l hlp ι h
  by_contra hne
  have hnot : (l : 𝓞 K) ∉ w.asIdeal := by
    intro hmem
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast] at hmem
    have hdvd : plc w ∣ l := (ringChar.spec (𝓞 K ⧸ w.asIdeal) l).1 hmem
    exact hne ((Nat.prime_dvd_prime_iff_eq (Formalism.EigenvalueLevelCeiling.ramBasic K w).1 hlp.out).1 hdvd)
  have hv : vw w (l : K) = 0 := by
    have h2 := ValuationZeroReduction.vw_eq_zero_of_not_mem w (l : 𝓞 K) hnot
    rwa [EmbeddingLemmas.cNat] at h2
  have h3 := h (l : K) (Nat.cast_ne_zero.2 hlp.out.ne_zero)
  rw [map_natCast, hv, Int.cast_zero, zero_div, Real.rpow_zero] at h3
  exact absurd h3 (norm_l_lt_one l).ne
end Formalism.L2.DIV
