-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.atomWindowRatioLimits
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:38:05.22669+00:00
-- url     : https://prove2.me/submissions/7f95302f-c101-461a-af88-222d6224f6c6

import Mathlib
open MeasureTheory Filter Set
open scoped Topology ENNReal
set_option autoImplicit false


/-- At fixed window width, tail-ratio convergence gives the two limiting bounds. -/
theorem solution
    (H : ℝ → ℝ) (d a c h : ℝ)
    (hf : Tendsto (fun x => H (x+h)/H x) atTop (nhds (Real.exp (-a*h))))
    (hb : Tendsto (fun x => H (x-h)/H x) atTop (nhds (Real.exp (a*h)))) :
    Tendsto (fun x => c*d*((H (x-h)/H x)-1)/h) atTop
      (nhds (c*d*(Real.exp (a*h)-1)/h)) ∧
    Tendsto (fun x => d*(1-H (x+h)/H x)/(h*c)) atTop
      (nhds (d*(1-Real.exp (-a*h))/(h*c))) := by
  exact ⟨((hb.sub tendsto_const_nhds).const_mul (c*d)).div_const h,
    ((tendsto_const_nhds.sub hf).const_mul d).div_const (h*c)⟩
