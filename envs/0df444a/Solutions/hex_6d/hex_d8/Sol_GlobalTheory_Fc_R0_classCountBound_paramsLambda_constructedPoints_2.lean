-- Prove2me | solution 2 for GlobalTheory.Fc.R0.classCountBound_paramsLambda_constructedPoints
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:18:23.922968+00:00
-- url     : https://prove2.me/submissions/79ab24bf-8f09-41dd-b272-fbdc97a6a8cb

import Mathlib
import Definitions.hex_75.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ClassCountBoundAtConstructedPoints
import Definitions.hex_b3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ScaleOneLeA
import Definitions.hex_48.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ClassNumberClosed
import Definitions.hex_5e.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ClassCountBoundParamsLambdaConstructedPoints
import Theorems.hex_07.hex_b2.Thm_GlobalTheory_Fc_R0_h_la_all
import Theorems.hex_c2.hex_31.Thm_GlobalTheory_Fc_R0_classCountBound_all_classes
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.R0
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Mem.Top GlobalTheory.Fc
namespace GlobalTheory.Fc.R0
theorem _root_.solution : ∀ (Bd : BdT) (Q : V4.Slot) (Lk : LkT Bd), R0.ClassCountBoundAtConstructedPoints Q Lk ∧ R0.LambdaConditionAtConstructedPoints Q Lk := by
  intro Bd Q Lk
  refine ⟨?_, ?_⟩
  · apply Row.of_sel
    intros
    exact classCountBound_all_classes _
  · apply Row.of_sel
    intros
    exact h_la_all _
end GlobalTheory.Fc.R0
