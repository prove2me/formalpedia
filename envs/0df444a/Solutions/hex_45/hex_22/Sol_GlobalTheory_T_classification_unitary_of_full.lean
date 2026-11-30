-- Prove2me | solution 1 for GlobalTheory.T.classification_unitary_of_full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:06:23.346581+00:00
-- url     : https://prove2.me/submissions/8ffe3940-1a59-4ce6-a415-bb01fb4edaec

import Mathlib
import Definitions.hex_45.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassificationUnitaryOfFull
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_d1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassificationUnitaryOfFullStatement
import Theorems.hex_3d.hex_c7.Thm_GlobalTheory_DSSU_classU_of_classF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ n : ℕ, (∀ ε : Fin n → Bool, ClassF ε) → ClassU n := by
  first | exact @GlobalTheory.DSSU.classU_of_classF | exact GlobalTheory.DSSU.classU_of_classF | (intros; apply GlobalTheory.DSSU.classU_of_classF <;> assumption)
end _root_.GlobalTheory.T
