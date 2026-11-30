-- Prove2me | solution 1 for V7.Stage3BelowTwoS3F.horizon_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:17:20.164496+00:00
-- url     : https://prove2.me/submissions/1a91524e-e995-44ca-8fcd-0ba1fefcc1c9

import Definitions.hex_64.hex_1c.Def_V7_Proofs_Stage3BelowTwoS3F_Normalization
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Definitions.hex_3e.hex_77.Def_V7_Proofs_Stage3BelowTwoS3F_AnalyticBridge

set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F
namespace V7.Stage3BelowTwoS3F
theorem _root_.solution (p eps M D : ℝ) :
    2 * Real.sqrt (M * D / ((p - 1) * eps)) ≤
      (horizon p eps M D : ℝ) := Nat.le_ceil _
end V7.Stage3BelowTwoS3F
