-- Prove2me | solution 1 for SoberonConvexBody.RadialLocalization.walsh_radial_ball_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:12:10.083914+00:00
-- url     : https://prove2.me/submissions/b605ff46-4b4e-4a74-ad89-8626732453a1

import Definitions.hex_32.hex_05.Def_SoberonConvexBody_BallLocalization
import Definitions.hex_f2.hex_a7.Def_SoberonConvexBody_Stability
import Definitions.hex_72.hex_73.Def_SoberonConvexBody_RadialLocalization
import Theorems.hex_21.hex_80.Thm_SoberonConvexBody_RadialLocalization_volume_radial_symmDiff_le
import Theorems.hex_90.hex_f4.Thm_SoberonConvexBody_ShellBounds_radialSet_subset_ball_two
import Theorems.hex_82.hex_d8.Thm_SoberonConvexBody_abs_walsh_restrict_sub_le_symmDiff


set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.RadialLocalization
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry ShellBounds BallLocal
namespace SoberonConvexBody.RadialLocalization
theorem _root_.solution (tau eps B : Real) (hB : 0 < B)
    (hsmall : |eps| * B ≤ 1/2)
    (hbound : forall u : E4, norm u=1 -> |angularPerturbation tau u| ≤ B)
    (c : HyperplaneCfg) (I : Walsh4.Index) :
    |walsh (radialMeasure tau eps) c I-walsh ballMeasure c I|
      ≤ 2048*B*|eps| := by
  have hball2 : volume (Metric.closedBall (0 : E4) 2) < ⊤ :=
    (isCompact_closedBall (0 : E4) 2).measure_lt_top
  have hrad : volume (radialSet tau eps) ≠ ⊤ :=
    ne_of_lt ((measure_mono (radialSet_subset_ball_two tau eps B hB hsmall hbound)).trans_lt hball2)
  have hball : volume (Metric.closedBall (0 : E4) 1) ≠ ⊤ :=
    (isCompact_closedBall (0 : E4) 1).measure_lt_top.ne
  have hsd := volume_radial_symmDiff_le tau eps B hB hsmall hbound
  have hsdFin : volume (symmDiff (radialSet tau eps) (Metric.closedBall (0 : E4) 1)) ≠ ⊤ :=
    ne_of_lt (hsd.trans_lt ENNReal.ofReal_lt_top)
  have hreal : volume.real (symmDiff (radialSet tau eps) (Metric.closedBall (0 : E4) 1))
      ≤ 128*B*|eps| := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsd
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 128*B*|eps|)] at h
    exact h
  have h := abs_walsh_restrict_sub_le_symmDiff c I hrad hball hsdFin
  change |walsh (radialMeasure tau eps) c I-walsh ballMeasure c I|
      ≤ 16*volume.real (symmDiff (radialSet tau eps) (Metric.closedBall (0 : E4) 1)) at h
  nlinarith only [h,hreal]
end SoberonConvexBody.RadialLocalization
