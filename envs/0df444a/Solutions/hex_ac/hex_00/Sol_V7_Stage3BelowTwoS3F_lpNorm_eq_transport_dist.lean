-- Prove2me | solution 1 for V7.Stage3BelowTwoS3F.lpNorm_eq_transport_dist
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:20:26.28552+00:00
-- url     : https://prove2.me/submissions/dfe5d679-a94e-4b4e-804c-b255e75d7441

import Definitions.hex_64.hex_1c.Def_V7_Proofs_Stage3BelowTwoS3F_Normalization
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Definitions.hex_3e.hex_77.Def_V7_Proofs_Stage3BelowTwoS3F_AnalyticBridge
import Theorems.hex_61.hex_42.Thm_O3_Stage2RouteC_lpNorm_eq_piLpNorm


set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F
namespace V7.Stage3BelowTwoS3F
theorem _root_.solution (p : ℝ) (hp : 1 ≤ p) (x y : Point d) :
    lpNorm p (x - y) =
      dist (WithLp.toLp (ENNReal.ofReal p) x : LpSpace p d)
        (WithLp.toLp (ENNReal.ofReal p) y : LpSpace p d) := by
  change O3.lpNorm p (x - y) = _
  rw [O3.Stage2RouteC.lpNorm_eq_piLpNorm hp]
  change ‖(WithLp.toLp (ENNReal.ofReal p) (x - y) : LpSpace p d)‖ =
    ‖(WithLp.toLp (ENNReal.ofReal p) x : LpSpace p d) -
      WithLp.toLp (ENNReal.ofReal p) y‖
  rfl
end V7.Stage3BelowTwoS3F
