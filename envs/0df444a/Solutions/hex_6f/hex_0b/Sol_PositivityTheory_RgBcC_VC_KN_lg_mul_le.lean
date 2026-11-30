-- Prove2me | solution 1 for PositivityTheory.RgBcC.VC.KN.lg_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:37:38.197379+00:00
-- url     : https://prove2.me/submissions/07f4589a-a9ef-4a56-a0a5-7f2ba1ee17ae

import Definitions.hex_34.hex_0a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_IntSmooth
import Definitions.hex_37.hex_d2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_KerNIdA
import Theorems.hex_f2.hex_f0.Thm_PositivityTheory_RgBcC_VC_KN_schatten_two_nonneg
import Theorems.hex_a8.hex_ef.Thm_PositivityTheory_RgBcC_VC_KN_schatten_two_mul_le
import Theorems.hex_1e.hex_ed.Thm_PositivityTheory_RgBcC_VC_KN_lg_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.VC PositivityTheory.RgBcC.VC.KN
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace PositivityTheory.RgBcC.VC.KN
theorem _root_.solution (a b : Mat n) : lg (a * b) ≤ lg a + lg b := by
  have h1 := schatten_two_mul_le a b
  have h2 := schatten_two_mul_le b⁻¹ a⁻¹
  have p1 := schatten_two_nonneg a
  have p2 := schatten_two_nonneg a⁻¹
  have p3 := schatten_two_nonneg b
  have p4 := schatten_two_nonneg b⁻¹
  have p5 := schatten_two_nonneg (a * b)
  have p6 := schatten_two_nonneg (b⁻¹ * a⁻¹)
  rw [lg_eq, lg_eq, lg_eq, ← Real.log_mul (by linarith) (by linarith), Matrix.mul_inv_rev]
  apply Real.log_le_log (by linarith)
  nlinarith [mul_nonneg p1 p3, mul_nonneg p1 p4, mul_nonneg p2 p3, mul_nonneg p2 p4]
end PositivityTheory.RgBcC.VC.KN
