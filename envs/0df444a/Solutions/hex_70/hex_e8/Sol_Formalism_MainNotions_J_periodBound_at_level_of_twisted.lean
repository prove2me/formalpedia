-- Prove2me | solution 1 for Formalism.MainNotions.J.periodBound_at_level_of_twisted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:27:15.279613+00:00
-- url     : https://prove2.me/submissions/34e612ad-b3a0-4c27-99ad-913dfeff3704

import Definitions.hex_62.hex_b2.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLj
import Definitions.hex_8c.hex_12.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLk
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_db.hex_c0.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLl
import Theorems.hex_4e.hex_11.Thm_Formalism_MainNotions_J_pairing_integrality_both_sides
import Theorems.hex_54.hex_1e.Thm_Formalism_MainNotions_J_levelColumn_of_sharpBound
import Theorems.hex_30.hex_67.Thm_Formalism_MainNotions_WeightDegreeSizes_period_integral_at_levelPrime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions.WeightDegreeSizes
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.J
theorem _root_.solution {Dx : DivX D} {T : TwForms D} (hD : DGamDef D) (hE : ∀ u, Formalism.MainNotions.product_first_zeroth_parts.ETDef D u L)
    (hN : NuAtTDef D L) (hG : LevelPrimeCoprimeStabiliser D) (hp : PeriodClassSumWeyl D) (h6T : TwistedChainIntegral D T) (hpT : TwistedPeriodIntegral D Dx T)
    (hTw : LevelPrimeColumnOtherTuples D Dx T) (h5 : ∀ u, Formalism.MainNotions.product_first_zeroth_parts.Conclusion5Sharp D u) (h6 : ∀ u, Formalism.MainNotions.product_first_zeroth_parts.Conclusion6 D u) : PeriodBoundAtLevelPrime D L :=
  period_integral_at_levelPrime (pairing_integrality_both_sides Dx T h6 h6T hp hpT).2 hD hE hN hG (levelColumn_of_sharpBound h5 hTw)
end Formalism.MainNotions.J
