-- Prove2me | solution 2 for GlobalTheory.T.wachModule_saturated_exactness_crystalline
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:27:31.888199+00:00
-- url     : https://prove2.me/submissions/06eb290a-6fd1-4dc0-8a5f-e98f1a3d06d4

import Mathlib
import Definitions.hex_16.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachModuleSaturatedExactnessCrystalline
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_0e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachModuleSaturatedExactnessCrystallineStatement
import Theorems.hex_b3.hex_f7.Thm_GlobalTheory_NL_Exact_exactness_of_N


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F), P6 D HW F := by
  first | exact @GlobalTheory.NL.Exact.exactness_of_N | exact GlobalTheory.NL.Exact.exactness_of_N | (intros; apply GlobalTheory.NL.Exact.exactness_of_N <;> assumption)
end _root_.GlobalTheory.T
