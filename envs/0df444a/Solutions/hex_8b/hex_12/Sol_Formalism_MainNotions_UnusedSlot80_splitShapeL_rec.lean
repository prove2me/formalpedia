-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.splitShapeL_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:31:39.099231+00:00
-- url     : https://prove2.me/submissions/addc90a4-ce31-454a-a190-d0f5c4d4a64c

import Definitions.hex_26.hex_5a.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplitPolarLOf
import Definitions.hex_f4.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesAdmittedOfLevels
import Definitions.hex_49.hex_65.Def_Formalism_SharpRestriction_LevelLetterCocycles_PolarToPoleOfCtx
import Definitions.hex_7c.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplitShapeLRec
import Theorems.hex_2a.hex_0f.Thm_Formalism_MainNotions_UnusedSlot80_Split_polarToPoleL_of
import Theorems.hex_96.hex_44.Thm_Formalism_MainNotions_UnusedSlot80_Split_splitShapeL_of_pieces
import Theorems.hex_0e.hex_e6.Thm_Formalism_MainNotions_UnusedSlot80_arc_coordinates_of_levels
import Theorems.hex_40.hex_52.Thm_Formalism_MainNotions_UnusedSlot80_splitPolarL_of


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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
namespace Formalism.MainNotions.UnusedSlot80
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
    (hArc : AdmArcA D HW F Cm) (h1 : LevelZeroModPLocal D HW) (h2 : LevelZeroModPRefinedLocal D HW) (h23 : Formalism.MainNotions.LiftingTheory.adm23 D HW F)
    (h9 : Formalism.MainNotions.TruncatedSeriesCountingBounds.adm9 D) : Split.SplitShapeL D HW :=
  Split.splitShapeL_of_pieces D HW (splitPolarL_of D HW F Cm hArc (arc_coordinates_of_levels D HW F Cm h1 h2) h23 h9)
    (Split.polarToPoleL_of D HW F Cm hArc)
end Formalism.MainNotions.UnusedSlot80
