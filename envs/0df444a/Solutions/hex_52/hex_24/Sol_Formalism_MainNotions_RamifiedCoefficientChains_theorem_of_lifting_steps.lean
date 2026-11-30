-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.theorem_of_lifting_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:49:44.545894+00:00
-- url     : https://prove2.me/submissions/60e9cc47-472d-4a04-978e-c7ec4cc9ea8e

import Mathlib
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_61.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalTheoryWindows
import Definitions.hex_86.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeFiniteCohomologyGeneratorBound
import Theorems.hex_26.hex_b2.Thm_Formalism_MainNotions_RamifiedCoefficientChains_openKR_of_steps
import Theorems.hex_e3.hex_df.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Theorem_C_of_open


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.RamifiedCoefficientChains
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (CA CB CK : ℝ)
    (h10 : adm10 D HW F CA CB CK) (hG : Formalism.MainNotions.LocalTheoryWindows.H1fGeneratorBoundAll D.loc) (hS : localLiftingConditionsGlobal D HW F) :
    aux₃ D HW F 25 := by
  exact Theorem_C_of_open D HW F 25 CA CB CK h10 (openKR_of_steps D HW F hG hS)
end Formalism.MainNotions.RamifiedCoefficientChains
