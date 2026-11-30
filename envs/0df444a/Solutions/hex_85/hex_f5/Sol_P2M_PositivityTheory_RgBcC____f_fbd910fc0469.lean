-- Prove2me | solution 1 for P2M_PositivityTheory_RgBcC____f_fbd910fc0469
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:03:32.455552+00:00
-- url     : https://prove2.me/submissions/8067460d-b7e5-4189-8736-99af4443dd11

import Definitions.hex_0d.hex_27.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InvCancelRight
import Definitions.hex_7f.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SymZeroCommFrameMatrix
import Theorems.hex_4a.hex_a8.Thm_P2M_PositivityTheory_RgBcC_lef__apply_d8c1cd76cc81
import Theorems.hex_93.hex_1c.Thm_P2M_PositivityTheory_RgBcC_neg_kron__34926f643573
import Theorems.hex_30.hex_0c.Thm_P2M_PositivityTheory_RgBcC_lef__apply_266b1b5cce85
import Theorems.hex_70.hex_03.Thm_PositivityTheory_RgBcC_cj_mul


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
include hC
namespace PositivityTheory.RgBcC
theorem _root_.solution (H : Mat n) : lefΓ n lam * lefε n lam H = -(lefε n lam H * lefΓ n lam) := by
  have hk : gamM (-1 : Matrix (Md n) (Md n) ℂ) * creL n (cf n H) = -(creL n (cf n H) * gamM (-1 : Matrix (Md n) (Md n) ℂ)) := by
    rw [(hC n (-1) (cf n H) 0).1, Matrix.neg_mulVec, Matrix.one_mulVec, map_neg, neg_mul]
  rw [lefΓ_apply, lefε_apply, cj_mul hu, cj_mul hu, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hk,
    neg_kron', map_neg]
end PositivityTheory.RgBcC
