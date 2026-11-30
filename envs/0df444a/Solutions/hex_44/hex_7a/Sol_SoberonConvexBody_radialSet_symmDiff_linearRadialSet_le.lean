-- Prove2me | solution 1 for SoberonConvexBody.radialSet_symmDiff_linearRadialSet_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:16:59.833199+00:00
-- url     : https://prove2.me/submissions/a5858a8f-6d26-40cf-a46e-181ce35df121

import Mathlib
import Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume
import Definitions.hex_9c.hex_68.Def_SoberonConvexBody_RadialComparison
import Theorems.hex_5b.hex_56.Thm_SoberonConvexBody_radialSet_subset_linearRadialSet
import Theorems.hex_36.hex_ca.Thm_SoberonConvexBody_shrunkenLinearRadialSet_subset_radialSet
import Theorems.hex_22.hex_03.Thm_SoberonConvexBody_sandwichedSet_symmDiff_linearRadialSet_le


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
    (hdelta : 2 * D * eps^2 < 1) :
    volume.real (symmDiff (radialSet tau eps) (linearRadialSet tau eps)) ≤
      8 * D * volume.real (Metric.closedBall (0 : E4) (3 / 2)) * eps^2 := by
  apply sandwichedSet_symmDiff_linearRadialSet_le hM hD0 hbound
    (heM.trans (by norm_num)) hdelta
  · exact shrunkenLinearRadialSet_subset_radialSet hM hDM hbound heM hsmallD
  · exact radialSet_subset_linearRadialSet hM hbound heM
end SoberonConvexBody
