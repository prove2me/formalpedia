-- Prove2me | solution 1 for PositivityTheory.RgBcC.swap_rhoW_k
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:18:58.309973+00:00
-- url     : https://prove2.me/submissions/eca73b67-0305-4a51-98e6-724d8ec0314c

import Definitions.hex_0d.hex_27.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InvCancelRight
import Definitions.hex_7f.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SymZeroCommFrameMatrix
import Theorems.hex_74.hex_aa.Thm_PositivityTheory_RgBcC_unit_inv_conj
import Theorems.hex_35.hex_00.Thm_PositivityTheory_RgBcC_isUnit_det_unitary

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
theorem _root_.solution (k : Matrix.unitaryGroup (Fin n) ℂ) : swapJ lam * rhoW lam k.1 = rhoW lam k.1 * swapJ lam := by
  have := (hS n lam).2.2.1 k.1 (isUnit_det_unitary hu hS k)
  rwa [unit_inv_conj hu hS k] at this
end PositivityTheory.RgBcC
