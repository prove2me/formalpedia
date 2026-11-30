-- Prove2me | solution 1 for GlobalTheory.PerVol.reIm_per
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:23:19.7133+00:00
-- url     : https://prove2.me/submissions/9eb157b4-a824-4aeb-94a8-1e4d0540730e

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_d3.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumePeriodTorusEqDetImaginary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
noncomputable section
open GlobalTheory GlobalTheory.PerVol
namespace GlobalTheory.PerVol
theorem _root_.solution {g : ℕ} (τ0 : Matrix (Fin g) (Fin g) ℂ) (x : Fl g) :
    reIm (per τ0 x) = Matrix.toLin' (perMat τ0) x := by
  funext i
  cases i with
  | inl i =>
    simp [reIm, per, perMat, Matrix.vecMul, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
      Matrix.fromBlocks, Complex.im_sum, Complex.re_sum, mul_comm]
  | inr i =>
    simp [reIm, per, perMat, Matrix.vecMul, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
      Matrix.fromBlocks, Complex.im_sum, Complex.re_sum, mul_comm, Matrix.one_apply]
end GlobalTheory.PerVol
