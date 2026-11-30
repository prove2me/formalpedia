-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.ExtendedOrderBound.toOrderBoundDigits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:21:34.203264+00:00
-- url     : https://prove2.me/submissions/91921938-b0f3-454c-8beb-a2558f1b4af9

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b4.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ObjSeg
import Definitions.hex_42.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_ObjBridge
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_25.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_ConclusionA2
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Theorems.hex_b0.hex_44.Thm_Formalism_MainNotions_ColumnSystems_HI_toExt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems
namespace ExtendedOrderBound
theorem _root_.solution {D : Formalism.BasicNotions.D7} {C0 CYb Cde Ck CD Cb CE1 CE2 Ct Cc : ℝ}
    (h : ExtendedOrderBound D C0 CYb Cde Ck CD Cb CE1 CE2 Ct Cc) : OrderBoundDigits D C0 CYb Cde Ck CD Cb CE1 CE2 Ct Cc :=
  fun X hD hHI hC => h X hD hHI.toExt hC
end ExtendedOrderBound
end Formalism.MainNotions.ColumnSystems
