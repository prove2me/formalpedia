-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.wach_cohomology_class_unramified_case
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:58:28.505292+00:00
-- url     : https://prove2.me/submissions/0db904b8-1cad-4cf8-99e1-524d1f027279

import Mathlib
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_c8.hex_3e.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusIterateUniformizerUnitProducts
import Theorems.hex_91.hex_0e.Thm_Formalism_MainNotions_UnusedSlot80_caseA_of_le_Kur_of_ne_two
import Theorems.hex_e3.hex_a6.Thm_Formalism_MainNotions_UnusedSlot80_wach_cohomology_class_unramified_functor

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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.UnusedSlot80
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (h : SecondFiltrationHypotheses D HW F) :
    SecondFiltrationEtale D HW F := fun l _ K LL hA _ =>
  wach_cohomology_class_unramified_functor ((HW l).W K 1 LL hA.2.2) (caseA_of_le_Kur_of_ne_two (D.loc l) (HW l) hA.2.2 hA.1 hA.2.1)
    (h.1 l K 1 LL hA.2.2) (h.2.1 l K 1 LL hA.2.2) (h.2.2 l K 1 LL hA.2.2)
    (((F l).E K 1 LL hA.2.2).tie.clK_res
      (((HW l).W K 1 LL hA.2.2).gamK_eq_one (caseA_of_le_Kur_of_ne_two (D.loc l) (HW l) hA.2.2 hA.1 hA.2.1).2.1
        (caseA_of_le_Kur_of_ne_two (D.loc l) (HW l) hA.2.2 hA.1 hA.2.1).2.2))
end Formalism.MainNotions.UnusedSlot80
