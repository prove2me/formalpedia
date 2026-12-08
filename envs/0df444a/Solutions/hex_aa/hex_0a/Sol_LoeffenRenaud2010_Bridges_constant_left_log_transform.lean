-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.constant_left_log_transform
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:26:48.849455+00:00
-- url     : https://prove2.me/submissions/80e42e97-9a6f-44cf-8b5a-4da4a32d6c83

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false

theorem solution (w : ℝ → ℝ) (L S : ℝ) (hC : ContDiff ℝ 2 w)
    (hN : ∀ t ≤ -L, w t = S) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ ∀ z, f (Real.exp z) = w z := by
  let f := fun x => if x ≤ 0 then S else w (Real.log x)
  refine ⟨f,?_ ,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : 0 < x
    · have hL : ContDiffAt ℝ 2 Real.log x := (Real.contDiffAt_log.mpr hx.ne')
      refine (hC.contDiffAt.comp x hL).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hx] with y hy
      simp [f,not_le_of_gt hy,Function.comp_def]
    · have hx' : x < Real.exp (-L) := (not_lt.mp hx).trans_lt (Real.exp_pos _)
      refine (contDiffAt_const (c := S)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds hx'] with y hy
      by_cases hy₀ : y ≤ 0
      · simp [f,hy₀]
      · have hypos := not_le.mp hy₀
        have hYL : Real.log y ≤ -L := by
          have H := Real.strictMonoOn_log (show y ∈ Ioi (0 : ℝ) from hypos)
            (show Real.exp (-L) ∈ Ioi (0 : ℝ) from Real.exp_pos _) hy
          rw [Real.log_exp] at H
          exact H.le
        simp [f,hy₀,hN _ hYL]
  · intro z
    simp [f,not_le_of_gt (Real.exp_pos _)]
