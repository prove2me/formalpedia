-- Prove2me | solution 1 for Formalism.MainNotions.RT.PeriodPointConditions.point_period_of_conditional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:17:01.932194+00:00
-- url     : https://prove2.me/submissions/3715221b-08d1-4dee-8a7e-5e0d43856ab9

import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_c6.hex_cf.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_AdmissibleFamilyOfThreshold
import Definitions.hex_0b.hex_b5.Def_Formalism_LocalToGlobal_HermitianForms_TiedSym
import Definitions.hex_74.hex_5b.Def_Formalism_LocalToGlobal_HermitianForms_BothSym
import Definitions.hex_fc.hex_69.Def_Formalism_SharpRestriction_Divisibility_StatementFT_PeriodPointConditions

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RT Formalism.MainNotions.RT.PeriodPointConditions
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions
attribute [local instance] MemberForms.clsPFin
namespace Formalism.MainNotions.RT.PeriodPointConditions
theorem _root_.solution {D : D7} {Dx : DivX D} {T : TwForms D} (h : PointPeriodConditional D Dx T) (t : PeriodTwistCompatibility D Dx T) :
    aPairAt D Dx T := ⟨h.1, h.2.1, (h.2.2 t).1, (h.2.2 t).2⟩
end Formalism.MainNotions.RT.PeriodPointConditions
