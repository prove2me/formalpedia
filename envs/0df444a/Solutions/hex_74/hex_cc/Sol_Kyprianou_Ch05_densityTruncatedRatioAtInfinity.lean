-- Prove2me | solution 1 for Kyprianou.Ch05.densityTruncatedRatioAtInfinity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T08:59:46.565873+00:00
-- url     : https://prove2.me/submissions/836bf525-2b99-4990-be86-5d9ed667e281

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Basic
open MeasureTheory Filter Set
set_option autoImplicit false

/-- A fixed initial truncation preserves the regular variation ratio at infinity. -/
theorem solution (u : Real → Real) (A y p : Real) (hy : 0 < y)
    (h : Tendsto (fun x : Real => u (x*y)/u x) atTop (nhds (y^p))) :
    Tendsto (fun x : Real =>
      (Ioi A).indicator u (x*y)/((Ioi A).indicator u x)) atTop (nhds (y^p)) := by
  apply h.congr'
  have hm : Tendsto (fun x : Real => x*y) atTop atTop := by
    simpa only [mul_comm, id_eq] using (tendsto_id.const_mul_atTop hy)
  filter_upwards [eventually_gt_atTop A,hm.eventually (eventually_gt_atTop A)] with x hx hxy
  simp [Set.indicator_of_mem (show x ∈ Ioi A from hx),
    Set.indicator_of_mem (show x*y ∈ Ioi A from hxy)]
