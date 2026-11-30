-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.liftb_HOne_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:38:34.003253+00:00
-- url     : https://prove2.me/submissions/e9529bb4-adae-4d7e-9e6a-45dfd80d9884

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_89.hex_a3.Thm_Formalism_MainNotions_LiftingTheory_liftb_oneGen
import Theorems.hex_1f.hex_bb.Thm_Formalism_MainNotions_LiftingTheory_lone_HOne0_holds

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
    (h : Good K s LL) : liftb_HOne ((HW l).W K s LL h) :=
  ⟨(lone_HOne0_holds D HW F l K s LL h).1, (lone_HOne0_holds D HW F l K s LL h).2,
    liftb_oneGen _ ((F l).E K s LL h).tie⟩
end Formalism.MainNotions.LiftingTheory
