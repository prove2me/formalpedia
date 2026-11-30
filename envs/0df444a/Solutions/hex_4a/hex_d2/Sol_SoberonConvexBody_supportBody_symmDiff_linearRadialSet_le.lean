-- Prove2me | solution 1 for SoberonConvexBody.supportBody_symmDiff_linearRadialSet_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:16:53.304219+00:00
-- url     : https://prove2.me/submissions/ac7fe8de-8f4a-4e2f-8ef6-52a4adebcdba

import Mathlib
import Definitions.hex_4b.hex_eb.Def_SoberonConvexBody_WulffComparison
import Definitions.hex_f2.hex_a7.Def_SoberonConvexBody_Stability
import Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume
import Theorems.hex_22.hex_03.Thm_SoberonConvexBody_sandwichedSet_symmDiff_linearRadialSet_le

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped Pointwise
namespace SoberonConvexBody
theorem _root_.solution
    {tau eps M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hbound : ∀ u : E4, ‖u‖ = 1 → |angularPerturbation tau u| ≤ M)
    (heM : |eps| * M ≤ 2)
    (hdelta : 2 * D * eps^2 < 1)
    (hinner : shrunkenLinearRadialSet tau eps D ⊆ supportBody tau eps)
    (houter : supportBody tau eps ⊆ linearRadialSet tau eps) :
    volume.real (symmDiff (supportBody tau eps) (linearRadialSet tau eps)) ≤
      8 * D * volume.real (Metric.closedBall (0 : E4) (3 / 2)) * eps^2 :=
  sandwichedSet_symmDiff_linearRadialSet_le
    hM hD hbound heM hdelta hinner houter
end SoberonConvexBody
