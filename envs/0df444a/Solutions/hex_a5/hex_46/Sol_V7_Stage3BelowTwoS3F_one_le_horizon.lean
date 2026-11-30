-- Prove2me | solution 1 for V7.Stage3BelowTwoS3F.one_le_horizon
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:42:28.806196+00:00
-- url     : https://prove2.me/submissions/61caaafd-f9c4-4507-b8c9-5cb06b1a1865

import Definitions.hex_64.hex_1c.Def_V7_Proofs_Stage3BelowTwoS3F_Normalization
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Definitions.hex_3e.hex_77.Def_V7_Proofs_Stage3BelowTwoS3F_AnalyticBridge
import Theorems.hex_88.hex_be.Thm_V7_Stage3BelowTwoS3F_horizon_ge

set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F
namespace V7.Stage3BelowTwoS3F
theorem _root_.solution {p eps M D : ℝ} (hp : 1 < p) (heps : 0 < eps)
    (hM : 0 < M) (hD : 0 < D) :
    1 ≤ horizon p eps M D := by
  have hsigma : 0 < p - 1 := sub_pos.mpr hp
  have hratio : 0 < M * D / ((p - 1) * eps) := by positivity
  have hceil := horizon_ge p eps M D
  have hsqrt : 0 < Real.sqrt (M * D / ((p - 1) * eps)) := Real.sqrt_pos.2 hratio
  exact Nat.ceil_pos.mpr (mul_pos (by norm_num) hsqrt)
end V7.Stage3BelowTwoS3F
