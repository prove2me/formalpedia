-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.initialDividendFundedGradient
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T02:59:22.946553+00:00
-- url     : https://prove2.me/submissions/2bf35da2-db03-4d4b-88e5-5cb651fe06be

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

open Set
set_option autoImplicit false


theorem solution (f : ℝ → ℝ) (x d R α : ℝ) (hf : Differentiable ℝ f)
    (hx : x ≤ R) (hd : 0 ≤ d) (hFund : d ≤ max 0 x)
    (hGrad : ∀ y ∈ Icc (0:ℝ) R, α ≤ deriv f y) :
    f (x-d)+α*d ≤ f x := by
  rcases hd.lt_or_eq with hdpos | hd0
  · have hxd0 : 0 ≤ x - d := by
      rcases le_total x 0 with h | h
      · rw [max_eq_left h] at hFund; linarith
      · rw [max_eq_right h] at hFund; linarith
    have hmono : MonotoneOn (fun y => f y - α * y) (Icc 0 R) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 R)
      · exact (hf.continuous.sub (continuous_const.mul continuous_id)).continuousOn
      · exact (hf.sub (differentiable_const _ |>.mul differentiable_id)).differentiableOn
      · intro y hy
        rw [interior_Icc] at hy
        have := hGrad y (Ioo_subset_Icc_self hy)
        have hd' : deriv (fun y => f y - α * y) y = deriv f y - α := by
          have := ((hf y).hasDerivAt.sub ((hasDerivAt_id y).const_mul α)).deriv
          simp at this; exact this
        rw [hd']; linarith
    have hxd : x - d ≤ x := by linarith
    have hx0 : 0 ≤ x := by linarith
    have := hmono ⟨hxd0, by linarith⟩ ⟨hx0, hx⟩ hxd
    simp only at this
    nlinarith
  · subst hd0; simp
#print axioms solution
