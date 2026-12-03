-- Prove2me | solution 1 for GlobalTheory.JSW.LogPos.hasSum_log
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:08:15.260173+00:00
-- url     : https://prove2.me/submissions/aa08a69f-9526-4d99-838e-7b9698e3c082

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

set_option autoImplicit false

theorem solution (S : Multiset ℂ) (h : ∀ w ∈ S, ‖w‖ < 1) :
    HasSum (fun n : ℕ => (S.map fun w => w ^ n).sum / n)
      (S.map fun w => -Complex.log (1 - w)).sum := by
  revert h
  refine Multiset.induction_on S ?_ ?_
  · intro _
    simpa using (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0)
  · intro w T ih h
    have hw : ‖w‖ < 1 := h w (by simp)
    have hT : ∀ z ∈ T, ‖z‖ < 1 := by
      intro z hz
      exact h z (by simp [hz])
    simpa only [Multiset.map_cons, Multiset.sum_cons, add_div] using
      (Complex.hasSum_taylorSeries_neg_log hw).add (ih hT)
