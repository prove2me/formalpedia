-- Prove2me | solution 1 for GlobalTheory.T.prv_twenty_five_of_blochKato_tateDuality_eulerChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T08:24:42.603834+00:00
-- url     : https://prove2.me/submissions/205d06d5-e30c-46c4-98d0-01e56f5d3e8b

import Mathlib
import Definitions.hex_f0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RamifiedCoefficientChainsPrvTwentyFive
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RamifiedCoefficientChainsPrvTwentyFiveStatement
import Theorems.hex_6e.hex_9c.Thm_GlobalTheory_Cyc_Cont_Bd_apply
import Theorems.hex_51.hex_24.Thm_GlobalTheory_ramifiedCoefficientChains_prv_twenty_five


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
theorem _root_.solution : GlobalTheory.Published.BlochKatoLocal → Formalism.GaloisCohomology.LocalTateDualityK → Formalism.GaloisCohomology.LocalEulerCharK → ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F), RamifiedCoefficientChains.aux₃ D HW F 25 := by
  first | exact @GlobalTheory.ramifiedCoefficientChains_prv_twenty_five | exact GlobalTheory.ramifiedCoefficientChains_prv_twenty_five | (intros; apply GlobalTheory.ramifiedCoefficientChains_prv_twenty_five <;> assumption)
end _root_.GlobalTheory.T
