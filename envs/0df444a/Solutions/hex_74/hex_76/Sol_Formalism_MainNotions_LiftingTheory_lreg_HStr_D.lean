-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.lreg_HStr_D
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:23:46.92222+00:00
-- url     : https://prove2.me/submissions/9c37ccd7-a0e2-4a06-9e96-d787f2071fc9

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_cd.hex_51.Thm_Formalism_MainNotions_LiftingTheory_lreg_HStr_of
import Theorems.hex_3f.hex_92.Thm_Formalism_MainNotions_LiftingTheory_lreg_reg_D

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
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (a1 : adm1 D HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ)
    (LL : FinExt l) (h : Good K s LL) (hC : lreg_HCompl ((HW l).W K s LL h)) :
    liftb_HStr ((HW l).W K s LL h) :=
  lreg_HStr_of _ (lreg_reg_D D HW F l K LL) (a1 l K s LL h) hC
end Formalism.MainNotions.LiftingTheory
