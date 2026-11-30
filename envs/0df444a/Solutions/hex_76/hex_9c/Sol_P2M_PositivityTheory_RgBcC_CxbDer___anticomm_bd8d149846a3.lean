-- Prove2me | solution 1 for P2M_PositivityTheory_RgBcC_CxbDer___anticomm_bd8d149846a3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:03:30.062082+00:00
-- url     : https://prove2.me/submissions/9ac3ffb9-06e6-49a4-8a5b-760123ed7c40

import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws
import Definitions.hex_5f.hex_9e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_ContractionDerivatives_SumSingleSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.CxbDer
open PositivityTheory.RgBcC
variable {n : ℕ}
namespace PositivityTheory.RgBcC.CxbDer
theorem _root_.solution (a b : Md n → ℂ) :
    ExteriorAlgebra.ι ℂ a * ExteriorAlgebra.ι ℂ b = -(ExteriorAlgebra.ι ℂ b * ExteriorAlgebra.ι ℂ a) := by
  exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap a b)
end PositivityTheory.RgBcC.CxbDer
