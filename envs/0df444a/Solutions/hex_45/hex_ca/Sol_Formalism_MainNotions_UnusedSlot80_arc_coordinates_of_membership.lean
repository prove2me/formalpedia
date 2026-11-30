-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.arc_coordinates_of_membership
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:26:34.962386+00:00
-- url     : https://prove2.me/submissions/cfe92c30-3922-41a9-bf09-0953ce39a272

import Definitions.hex_c4.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfFrame
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Theorems.hex_a1.hex_40.Thm_Formalism_MainNotions_UnusedSlot80_ArcFrameL_of
import Theorems.hex_24.hex_b3.Thm_Formalism_MainNotions_UnusedSlot80_arc_coordinates_of_frame


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
namespace Formalism.MainNotions.UnusedSlot80
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (hSC : SecCritL D HW) : ArcCoordinatesTheorem D HW F Cm := fun h =>
  arc_coordinates_of_frame D HW F Cm (ArcFrameL_of D HW F Cm h hSC) h
end Formalism.MainNotions.UnusedSlot80
