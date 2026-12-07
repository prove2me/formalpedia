-- Prove2me | solution 2 for AvramDividend.Classical.causal_weighted_kernel_continuous_positive
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:58:19.101206+00:00
-- url     : https://prove2.me/submissions/55fc9d35-5332-44d4-bbd8-e5210eb80e36

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.ContinuousMap.Basic

open Set
theorem solution
    (K : ℝ → ℝ) (w β : ℝ)
    (hK : ContinuousOn K (Ioi (0 : ℝ))) :
    ContinuousOn (fun t : ℝ => Real.exp (-w * t) * (β + K t))
      (Ioi (0 : ℝ)) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
