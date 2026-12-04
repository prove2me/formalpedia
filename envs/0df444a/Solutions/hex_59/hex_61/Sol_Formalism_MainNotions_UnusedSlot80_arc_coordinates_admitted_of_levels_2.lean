-- Prove2me | solution 2 for Formalism.MainNotions.UnusedSlot80.arc_coordinates_admitted_of_levels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:32:48.043511+00:00
-- url     : https://prove2.me/submissions/8f6c3c50-efce-4ea4-a416-248666925b23

import Definitions.hex_59.hex_f1.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfLevelZeroParts
import Definitions.hex_f4.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesAdmittedOfLevels
import Theorems.hex_0e.hex_e6.Thm_Formalism_MainNotions_UnusedSlot80_arc_coordinates_of_levels

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
namespace Formalism.MainNotions.UnusedSlot80
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (hA : AdmArcA D HW F Cm) (h1 : LevelZeroModPLocal D HW) (h2 : LevelZeroModPRefinedLocal D HW) :
    ArcLiftingCoordinates D HW F Cm :=
  arc_coordinates_of_levels D HW F Cm h1 h2 hA
end Formalism.MainNotions.UnusedSlot80
