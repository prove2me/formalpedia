-- Prove2me | solution 1 for GlobalTheory.T.exists_unitaryCover_lift_blockDiagonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:50:55.272422+00:00
-- url     : https://prove2.me/submissions/3a3f0271-270a-4878-99bf-56f8384f2d1b

import Mathlib
import Definitions.hex_38.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryCoverLiftBlockDiagonal
import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_ac.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryCoverLiftBlockDiagonalStatement
import Theorems.hex_74.hex_c5.Thm_GlobalTheory_PolarU_exists_lift_blocks


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p q : ℕ) (T : GrpData p q), ∀ U ∈ Matrix.unitaryGroup (Fin p) ℂ, ∀ V ∈ Matrix.unitaryGroup (Fin q) ℂ, ∃ k ∈ T.Kset, matG T k = Matrix.fromBlocks U 0 0 V := by
  first | exact @GlobalTheory.PolarU.exists_lift_blocks | exact GlobalTheory.PolarU.exists_lift_blocks | (intros; apply GlobalTheory.PolarU.exists_lift_blocks <;> assumption)
end _root_.GlobalTheory.T
