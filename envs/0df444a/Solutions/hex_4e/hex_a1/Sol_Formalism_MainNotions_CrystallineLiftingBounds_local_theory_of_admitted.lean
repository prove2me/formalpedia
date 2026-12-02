-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingBounds.local_theory_of_admitted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T14:10:03.145325+00:00
-- url     : https://prove2.me/submissions/747241e2-a154-42f3-b40a-437b3c245518

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_f1.hex_77.Thm_Formalism_MainNotions_CrystallineLiftingBounds_wach_lemma_of_admitted
import Theorems.hex_70.hex_75.Thm_Formalism_MainNotions_CrystallineLiftingBounds_lifting_theorem_of_admitted

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingBounds
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
namespace Formalism.MainNotions.CrystallineLiftingBounds
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (h : admitted D HW F Cm) : aux₃ D HW F 23 32 32 :=
  ⟨wach_lemma_of_admitted D HW F Cm h, lifting_theorem_of_admitted D HW F Cm h⟩
end Formalism.MainNotions.CrystallineLiftingBounds
