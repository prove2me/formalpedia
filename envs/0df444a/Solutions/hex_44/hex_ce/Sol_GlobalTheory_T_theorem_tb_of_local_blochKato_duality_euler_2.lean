-- Prove2me | solution 2 for GlobalTheory.T.theorem_tb_of_local_blochKato_duality_euler
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T07:21:51.177715+00:00
-- url     : https://prove2.me/submissions/b9434be6-841a-41ef-8e25-6526cdf56adf

import Mathlib
import Definitions.hex_aa.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TheoremTbOfLocalBlochKatoDualityEuler
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_7f.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TheoremTbOfLocalBlochKatoDualityEulerStatement
import Theorems.hex_22.hex_47.Thm_GlobalTheory_TheoremTBRecords_aux_of_blochKato_tateDuality_eulerChar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.BlochKatoLocal → Formalism.GaloisCohomology.LocalTateDualityK → Formalism.GaloisCohomology.LocalEulerCharK → ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F), LocalSituation.Conclusion4 D HW F := by
  first | exact @GlobalTheory.TheoremTBRecords.aux_of_blochKato_tateDuality_eulerChar | exact GlobalTheory.TheoremTBRecords.aux_of_blochKato_tateDuality_eulerChar | (intros; apply GlobalTheory.TheoremTBRecords.aux_of_blochKato_tateDuality_eulerChar <;> assumption)
end _root_.GlobalTheory.T
