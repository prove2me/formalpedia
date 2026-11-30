-- Prove2me | solution 1 for PositivityTheory.RgBcC.VC.NAvgH.lg_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:37:47.163464+00:00
-- url     : https://prove2.me/submissions/4015a840-e88e-4d28-ad3e-65f9f78972a7

import Definitions.hex_34.hex_0a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_IntSmooth
import Definitions.hex_07.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_SecondCountableG
import Theorems.hex_3b.hex_81.Thm_P2M_PositivityTheory_RgBcC_VC_NAvgH_sq_nonneg__a709a7af78db
import Theorems.hex_cb.hex_61.Thm_PositivityTheory_RgBcC_VC_NAvgH_sq_mul_le
import Theorems.hex_a3.hex_f9.Thm_PositivityTheory_RgBcC_VC_NAvgH_lg_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Topology
open scoped ContDiff ComplexConjugate
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.VC PositivityTheory.RgBcC.VC.NAvgH
open PositivityTheory.RgBcC PositivityTheory.RgBcC.VC
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace PositivityTheory.RgBcC.VC.NAvgH
theorem _root_.solution (A B : Mat n) : lg (A * B) ≤ lg A + lg B := by
  rw [lg_eq, lg_eq, lg_eq, Matrix.mul_inv_rev]
  have hA := sq_nonneg' A; have hA' := sq_nonneg' A⁻¹; have hB := sq_nonneg' B; have hB' := sq_nonneg' B⁻¹
  have hxA : 0 < 1 + sq A + sq A⁻¹ := by linarith
  have hxB : 0 < 1 + sq B + sq B⁻¹ := by linarith
  have hxAB : 0 < 1 + sq (A * B) + sq (B⁻¹ * A⁻¹) := by
    have := sq_nonneg' (A * B); have := sq_nonneg' (B⁻¹ * A⁻¹); linarith
  rw [← Real.log_mul hxA.ne' hxB.ne']
  apply Real.log_le_log hxAB
  have e1 := sq_mul_le A B
  have e2 := sq_mul_le B⁻¹ A⁻¹
  nlinarith [mul_nonneg hA hB, mul_nonneg hA' hB', mul_nonneg hA hB', mul_nonneg hA' hB]
end PositivityTheory.RgBcC.VC.NAvgH
