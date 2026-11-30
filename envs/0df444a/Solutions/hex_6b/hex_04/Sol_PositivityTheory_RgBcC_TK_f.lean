-- Prove2me | solution 1 for PositivityTheory.RgBcC.TK_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:37:44.52565+00:00
-- url     : https://prove2.me/submissions/ec155b7f-0dfe-4317-a9ce-774dbdc69a77

import Definitions.hex_0d.hex_27.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InvCancelRight
import Definitions.hex_7f.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SymZeroCommFrameMatrix
import Theorems.hex_fd.hex_7c.Thm_PositivityTheory_RgBcC_lefT_apply
import Theorems.hex_6e.hex_4e.Thm_PositivityTheory_RgBcC_swap_rhoW_k
import Theorems.hex_70.hex_03.Thm_PositivityTheory_RgBcC_cj_mul
import Theorems.hex_ba.hex_87.Thm_PositivityTheory_RgBcC_frame_zero_apply
import Theorems.hex_34.hex_6f.Thm_PositivityTheory_RgBcC_lefFr_apply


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
theorem _root_.solution (k : Matrix.unitaryGroup (Fin n) ℂ) : lefT n lam * lefFr n lam k.1 = lefFr n lam k.1 * lefT n lam := by
  rw [lefT_apply, lefFr_apply, frame_zero_apply, cj_mul hu, cj_mul hu, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    swap_rhoW_k hu hS k, one_mul, mul_one]
end PositivityTheory.RgBcC
