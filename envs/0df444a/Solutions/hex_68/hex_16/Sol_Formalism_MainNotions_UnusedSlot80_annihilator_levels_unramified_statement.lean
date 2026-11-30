-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.annihilator_levels_unramified_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:53:16.752139+00:00
-- url     : https://prove2.me/submissions/d944ab67-8d68-4cd4-b565-85082dcf5985

import Mathlib
import Definitions.hex_a3.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsOfGrading
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_d9.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsUnramifiedStatement
import Theorems.hex_32.hex_42.Thm_Formalism_MainNotions_UnusedSlot80_killLevFacts_of
import Theorems.hex_5c.hex_78.Thm_Formalism_MainNotions_UnusedSlot80_annihilator_levels_of_grading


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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL
namespace Formalism.MainNotions.UnusedSlot80
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) : KillerLevelsTheorem D HW F Cm := fun hAdm =>
  annihilator_levels_of_grading D HW F Cm (killLevFacts_of D HW F hAdm.2) hAdm
end Formalism.MainNotions.UnusedSlot80
