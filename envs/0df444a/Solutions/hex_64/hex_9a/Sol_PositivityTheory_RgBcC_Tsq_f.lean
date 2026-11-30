-- Prove2me | solution 1 for PositivityTheory.RgBcC.Tsq_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:00:34.838393+00:00
-- url     : https://prove2.me/submissions/8a845f70-3c04-4d86-8a2f-742601c2d36c

import Definitions.hex_0d.hex_27.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InvCancelRight
import Definitions.hex_7f.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SymZeroCommFrameMatrix
import Theorems.hex_fd.hex_7c.Thm_PositivityTheory_RgBcC_lefT_apply
import Theorems.hex_70.hex_03.Thm_PositivityTheory_RgBcC_cj_mul
import Theorems.hex_3c.hex_c6.Thm_PositivityTheory_RgBcC_cj_one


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
open scoped Kronecker ContDiff ComplexConjugate
open PositivityTheory PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat hb)
variable {n : ℕ} {lam : Fin n → ℤ}
variable (hu : IsUnit (sqQ lam)) (hS : SwapLaws)
include hu hS
namespace PositivityTheory.RgBcC
theorem _root_.solution : lefT n lam * lefT n lam = 1 := by
  rw [lefT_apply, cj_mul hu, ← mul_kronecker_mul, mul_one, (hS n lam).1, one_kronecker_one, cj_one hu]
end PositivityTheory.RgBcC
