-- Prove2me | solution 1 for GlobalTheory.T.hermitianClassNumberItems_all_ranks
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:44:43.701624+00:00
-- url     : https://prove2.me/submissions/2d4f4181-f3ec-4452-bc56-3c49c8a6a693

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianClassNumberItemsAllRanks
import Definitions.hex_03.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PNamed
import Definitions.hex_67.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianClassNumberItemsAllRanksStatement
import Theorems.hex_dd.hex_23.Thm_GlobalTheory_classItemsAt_all
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (n : ℕ), ClassItemsAt D n := by
  first | exact @GlobalTheory.classItemsAt_all | exact GlobalTheory.classItemsAt_all | (intros; apply GlobalTheory.classItemsAt_all <;> assumption)
