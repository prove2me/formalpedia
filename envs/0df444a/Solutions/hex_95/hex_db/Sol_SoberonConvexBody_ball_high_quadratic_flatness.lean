-- Prove2me | solution 1 for SoberonConvexBody.ball_high_quadratic_flatness
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:08:38.103699+00:00
-- url     : https://prove2.me/submissions/edf6973e-5a77-4bde-a859-48735f789551

import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
import Definitions.hex_72.hex_73.Def_SoberonConvexBody_RadialLocalization
import Definitions.hex_88.hex_ba.Def_SoberonConvexBody_Geometry
import Theorems.hex_16.hex_04.Thm_SoberonConvexBody_BallLocal_high_quadratic_flatness


set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
namespace SoberonConvexBody
theorem _root_.solution :
    ∃ delta C : ℝ, 0 < delta ∧ 0 < C ∧
      ∀ d c q,
        0 ≤ d → d < delta →
        UnitCfg c → Tensors.IsONFrame q →
        (∀ i, |c.offset i| ≤ d) →
        (∀ i, ‖c.normal i - q i‖ ≤ d) →
        ‖highWalsh (volume.restrict (Metric.closedBall (0 : E4) 1)) c‖
          ≤ C * d ^ 2 := by
  exact BallLocal.high_quadratic_flatness
end SoberonConvexBody
