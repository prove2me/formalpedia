-- Prove2me | solution 1 for SoberonConvexBody.BallCompactness.continuousAt_closedSign
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:04:16.263115+00:00
-- url     : https://prove2.me/submissions/67f37a69-30f5-4dd1-b3b9-451e240341fc

import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
import Definitions.hex_88.hex_cd.Def_SoberonConvexBody_BallCompactness

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallCompactness
open Set MeasureTheory Filter
open scoped BigOperators Topology
open Tensors SphereGeometry BallLocal BallReflection
namespace SoberonConvexBody.BallCompactness
theorem _root_.solution {r : Real} (hr : r ≠ 0) : ContinuousAt closedSign r := by
  rcases lt_or_gt_of_ne hr with hn | hp
  · have he : closedSign =ᶠ[nhds r] (fun _ => (-1 : Real)) := by
      filter_upwards [isOpen_Iio.mem_nhds hn] with x hx
      exact if_neg (not_le_of_gt hx)
    have hv : closedSign r = -1 := if_neg (not_le_of_gt hn)
    change Tendsto closedSign (nhds r) (nhds (closedSign r))
    rw [hv]
    exact tendsto_const_nhds.congr' he.symm
  · have he : closedSign =ᶠ[nhds r] (fun _ => (1 : Real)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hp] with x hx
      exact if_pos hx.le
    have hv : closedSign r = 1 := if_pos hp.le
    change Tendsto closedSign (nhds r) (nhds (closedSign r))
    rw [hv]
    exact tendsto_const_nhds.congr' he.symm
end SoberonConvexBody.BallCompactness
