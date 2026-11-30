-- Prove2me | solution 1 for PositivityTheory.RgBcC.CxeAvg.isUnit_det_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:09:59.668697+00:00
-- url     : https://prove2.me/submissions/1b06e283-326c-4cae-98f6-a6ed8391b1aa

import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws
import Definitions.hex_47.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_IntegralMulRightHaar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.CxeAvg
open PositivityTheory.RgTw (Mat)
variable {n : ℕ}
namespace PositivityTheory.RgBcC.CxeAvg
theorem _root_.solution (k : UK n) : IsUnit (k.1.det) := by
  have h := Matrix.det_of_mem_unitary k.2
  exact ⟨⟨_, _, Unitary.mul_star_self_of_mem h, Unitary.star_mul_self_of_mem h⟩, rfl⟩
end PositivityTheory.RgBcC.CxeAvg
