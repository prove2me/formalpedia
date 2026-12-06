-- Prove2me | solution 1 for GlobalTheory.Fc.R0.classCountBound_paramsLambda_constructedPoints
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:39:19.84578+00:00
-- url     : https://prove2.me/submissions/622880ec-3792-4a12-acbe-fd0632424274

import Mathlib
import Definitions.hex_75.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ClassCountBoundAtConstructedPoints
import Definitions.hex_b3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ScaleOneLeA
import Definitions.hex_48.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ClassNumberClosed
import Definitions.hex_5e.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ClassCountBoundParamsLambdaConstructedPoints
import Theorems.hex_c2.hex_31.Thm_GlobalTheory_Fc_R0_classCountBound_all_classes
import Theorems.hex_07.hex_b2.Thm_GlobalTheory_Fc_R0_h_la_all
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.Fc
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top
end GlobalTheory.Fc
end
end
section
noncomputable section
namespace GlobalTheory.Fc
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top
end GlobalTheory.Fc
end
end
section
noncomputable section
namespace GlobalTheory.Fc
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top
variable {Bd : BdT} (Q : V4.Slot) (Lk : LkT Bd)
variable {Q Lk}
end GlobalTheory.Fc
end
end
section
noncomputable section
namespace GlobalTheory.Fc
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top
variable {Bd : BdT} (Q : V4.Slot) (Lk : LkT Bd)
variable {Q Lk}
end GlobalTheory.Fc
end
end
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
theorem solution : ∀ (Bd : BdT) (Q : V4.Slot) (Lk : LkT Bd), R0.ClassCountBoundAtConstructedPoints Q Lk ∧ R0.LambdaConditionAtConstructedPoints Q Lk := by
  intro Bd Q Lk
  refine ⟨?_, ?_⟩
  · apply Row.of_sel
    intros
    exact classCountBound_all_classes _
  · apply Row.of_sel
    intros
    exact h_la_all _
