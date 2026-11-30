-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.ruleGr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:43:07.548478+00:00
-- url     : https://prove2.me/submissions/28e71da8-c747-4388-85f4-d4d800e4e302

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_49.hex_ea.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleGr
import Theorems.hex_96.hex_c1.Thm_Formalism_MainNotions_V_Pf_V2_Calc_Std_isNoetherianRing
import Theorems.hex_bf.hex_74.Thm_Formalism_MainNotions_V_Pf_V2_Calc_sub_isGr
import Theorems.hex_63.hex_9b.Thm_Formalism_MainNotions_V_Pf_V2_Calc_quo_isGr
import Theorems.hex_16.hex_77.Thm_Formalism_MainNotions_V_Pf_V2_Calc_shift_isGr
import Theorems.hex_3e.hex_14.Thm_Formalism_MainNotions_V_Pf_V2_Calc_range_isHomSub
import Theorems.hex_a1.hex_39.Thm_Formalism_MainNotions_V_Pf_V2_Calc_ker_isHomSub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open DirectSum
namespace Formalism.MainNotions.V.Pf.V2.Calc
theorem _root_.solution : RuleGr := by
  intro k X F hF
  have : IsNoetherianRing X.R := Std.isNoetherianRing X.𝒜 X.std
  refine ⟨fun N hN => ⟨sub_isGr X.𝒜 hF hN, quo_isGr X.𝒜 hF hN⟩, fun d => shift_isGr X.𝒜 hF d,
    fun d s hs => ⟨quo_isGr X.𝒜 hF (range_isHomSub X.𝒜 hF hs),
      shift_isGr X.𝒜 (sub_isGr X.𝒜 hF (ker_isHomSub X.𝒜 hF hs)) d⟩⟩
end Formalism.MainNotions.V.Pf.V2.Calc
