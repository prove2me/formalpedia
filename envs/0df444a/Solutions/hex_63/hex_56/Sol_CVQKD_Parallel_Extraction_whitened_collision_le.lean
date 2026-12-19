-- Prove2me | solution 1 for CVQKD.Parallel.Extraction.whitened_collision_le
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:50.908904+00:00
-- url     : https://prove2.me/submissions/dea08872-dd4b-4e63-a3de-0abebf68f79d

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_8e.hex_25.Def_CVQKD_Parallel_Extraction_Whitening
import Theorems.hex_fe.hex_22.Thm_HermitianMat_inner_mono

noncomputable section

/-! Finite singularity-safe whitening and the weighted Schatten estimate.
There are no inverses in this construction. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Extraction
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem solution (S : Matrix I I ℂ) (B : HermitianMat I ℂ)
    (hB : 0 ≤ B) (hBS : B.mat ≤ CFC.sqrt S) :
    ‖B‖ ^ 2 ≤ (fourthRoot S * B.mat * fourthRoot S).trace.re := by
  let Q : HermitianMat I ℂ := ⟨CFC.sqrt S, (CFC.sqrt_nonneg S).isSelfAdjoint⟩
  have hm := HermitianMat.inner_mono hB (show B ≤ Q from hBS)
  rw [real_inner_self_eq_norm_sq] at hm
  change ‖B‖ ^ 2 ≤ (B.mat * CFC.sqrt S).trace.re at hm
  have ht : (fourthRoot S * B.mat * fourthRoot S).trace =
      (B.mat * CFC.sqrt S).trace := by
    rw [Matrix.trace_mul_cycle, fourthRoot_sq, Matrix.trace_mul_comm]
  rw [ht]
  exact hm
