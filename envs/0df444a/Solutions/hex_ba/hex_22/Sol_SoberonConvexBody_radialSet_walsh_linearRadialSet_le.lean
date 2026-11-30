-- Prove2me | solution 1 for SoberonConvexBody.radialSet_walsh_linearRadialSet_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:17:57.265722+00:00
-- url     : https://prove2.me/submissions/31e782ae-14c5-474b-84b8-f76f58119670

import Mathlib
import Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume
import Definitions.hex_9c.hex_68.Def_SoberonConvexBody_RadialComparison
import Theorems.hex_5b.hex_56.Thm_SoberonConvexBody_radialSet_subset_linearRadialSet
import Theorems.hex_44.hex_7a.Thm_SoberonConvexBody_radialSet_symmDiff_linearRadialSet_le
import Theorems.hex_82.hex_d8.Thm_SoberonConvexBody_abs_walsh_restrict_sub_le_symmDiff
import Theorems.hex_0b.hex_dc.Thm_SoberonConvexBody_linearRadialSet_subset_closedBall_three_halves
import Theorems.hex_37.hex_1c.Thm_SoberonConvexBody_symmDiff_eq_sdiff_of_subset


set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
namespace SoberonConvexBody
theorem _root_.solution
    {tau eps M D : ℝ} (hM : 0 ≤ M) (hD0 : 0 ≤ D) (hDM : M^2 ≤ D)
    (hbound : ∀ u : E4, ‖u‖ = 1 → |angularPerturbation tau u| ≤ M)
    (heM : |eps| * M ≤ 1)
    (hsmallD : D * eps^2 ≤ 1 / 4)
    (hdelta : 2 * D * eps^2 < 1)
    (c : HyperplaneCfg) (I : Walsh4.Index) :
    |walsh (radialMeasure tau eps) c I -
      walsh (volume.restrict (linearRadialSet tau eps)) c I| ≤
      128 * D * volume.real (Metric.closedBall (0 : E4) (3 / 2)) * eps^2 := by
  have houter := radialSet_subset_linearRadialSet hM hbound heM
  have hlin_ball := linearRadialSet_subset_closedBall_three_halves hM hbound
    (heM.trans (by norm_num))
  have hballfin : volume (Metric.closedBall (0 : E4) (3 / 2)) ≠ ⊤ :=
    (isCompact_closedBall (0 : E4) (3 / 2)).measure_ne_top
  have hlinfin : volume (linearRadialSet tau eps) ≠ ⊤ :=
    measure_ne_top_of_subset hlin_ball hballfin
  have hradfin : volume (radialSet tau eps) ≠ ⊤ :=
    measure_ne_top_of_subset houter hlinfin
  have hsymfin : volume (symmDiff (radialSet tau eps)
      (linearRadialSet tau eps)) ≠ ⊤ := by
    have hsub : symmDiff (radialSet tau eps) (linearRadialSet tau eps) ⊆
        linearRadialSet tau eps := by
      rw [symmDiff_comm, symmDiff_eq_sdiff_of_subset houter]
      exact sdiff_subset
    exact measure_ne_top_of_subset hsub hlinfin
  have hstable := abs_walsh_restrict_sub_le_symmDiff
    (A := radialSet tau eps) (B := linearRadialSet tau eps) c I
    hradfin hlinfin hsymfin
  have hvol := radialSet_symmDiff_linearRadialSet_le
    hM hD0 hDM hbound heM hsmallD hdelta
  unfold radialMeasure
  calc
    |walsh (volume.restrict (radialSet tau eps)) c I -
      walsh (volume.restrict (linearRadialSet tau eps)) c I|
        ≤ 16 * volume.real (symmDiff (radialSet tau eps)
            (linearRadialSet tau eps)) := hstable
    _ ≤ 16 *
        (8 * D * volume.real (Metric.closedBall (0 : E4) (3 / 2)) * eps^2) :=
          mul_le_mul_of_nonneg_left hvol (by norm_num)
    _ = 128 * D * volume.real (Metric.closedBall (0 : E4) (3 / 2)) * eps^2 := by ring
end SoberonConvexBody
