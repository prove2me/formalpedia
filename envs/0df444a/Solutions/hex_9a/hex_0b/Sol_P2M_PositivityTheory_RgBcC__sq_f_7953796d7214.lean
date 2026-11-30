-- Prove2me | solution 1 for P2M_PositivityTheory_RgBcC__sq_f_7953796d7214
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:03:33.609214+00:00
-- url     : https://prove2.me/submissions/285217e0-f155-45a0-b757-c8c0cd95097f

import Definitions.hex_0d.hex_27.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InvCancelRight
import Definitions.hex_7f.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SymZeroCommFrameMatrix
import Theorems.hex_4a.hex_a8.Thm_P2M_PositivityTheory_RgBcC_lef__apply_d8c1cd76cc81
import Theorems.hex_af.hex_7b.Thm_P2M_PositivityTheory_RgBcC_gam_mul__e461c2cc89bf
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
variable (hu : IsUnit (sqQ lam)) (hG : GamMul) (hC : GamCre)
include hu hG
namespace PositivityTheory.RgBcC
theorem _root_.solution : lefΓ n lam * lefΓ n lam = 1 := by
  rw [lefΓ_apply, cj_mul hu, ← mul_kronecker_mul, gam_mul' hu hG, neg_one_mul, neg_neg, (hG n).1, mul_one,
    one_kronecker_one, cj_one hu]
end PositivityTheory.RgBcC
