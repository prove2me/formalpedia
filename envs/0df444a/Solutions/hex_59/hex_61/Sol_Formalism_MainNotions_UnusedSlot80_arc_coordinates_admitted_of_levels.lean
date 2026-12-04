-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.arc_coordinates_admitted_of_levels
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:47:16.241484+00:00
-- url     : https://prove2.me/submissions/c22b1b93-db11-47fa-8757-99ca086817f0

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
theorem solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (hA : AdmArcA D HW F Cm) (h1 : LevelZeroModPLocal D HW) (h2 : LevelZeroModPRefinedLocal D HW) :
    ArcLiftingCoordinates D HW F Cm := by
  exact arc_coordinates_of_levels D HW F Cm h1 h2 hA
