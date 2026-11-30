-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.hstr_HStr_D
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:36:32.876424+00:00
-- url     : https://prove2.me/submissions/c1cde86f-3154-4fe8-b708-e98f171691c8

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_74.hex_76.Thm_Formalism_MainNotions_LiftingTheory_lreg_HStr_D
import Theorems.hex_8e.hex_f4.Thm_Formalism_MainNotions_LiftingTheory_hstr_CompleteB_D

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
    (LL : FinExt l) (h : Good K s LL) : liftb_HStr ((HW l).W K s LL h) :=
  lreg_HStr_D D HW F a1 l K s LL h (fun T hT => hstr_CompleteB_D D HW F a1 l K s LL h T hT)
end Formalism.MainNotions.LiftingTheory
