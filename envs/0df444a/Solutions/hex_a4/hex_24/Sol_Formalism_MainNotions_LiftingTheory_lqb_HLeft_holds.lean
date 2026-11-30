-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.lqb_HLeft_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:37:31.014128+00:00
-- url     : https://prove2.me/submissions/a3fda32f-3c35-430a-a054-f65f6317d7d4

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_ce.hex_68.Thm_Formalism_MainNotions_LiftingTheory_linj_map_inj
import Theorems.hex_b8.hex_67.Thm_Formalism_MainNotions_LiftingTheory_linj_map_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l)
    (h : Good K s LL) : lqb_HLeft ((HW l).W K s LL h) := fun _ _ _ ι π hses =>
  ⟨linj_map_inj _ ((F l).E K s LL h).tie ι π hses, linj_map_zero _ ((F l).E K s LL h).tie ι π hses⟩
end Formalism.MainNotions.LiftingTheory
