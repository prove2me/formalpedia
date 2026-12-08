-- Prove2me | solution 1 for Noba2018.Periodic.nonnegativeFromProfileSlopes
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:36:18.189853+00:00
-- url     : https://prove2.me/submissions/abcc7cff-df7c-4d5a-90c9-8ba47657720e

import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set
noncomputable section
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (b : ℝ) (hb : 0 ≤ b) (hF0 : 0 ≤ f 0)
    (hc : ContinuousOn f (Ici 0)) (hd : ∀ x > 0, DifferentiableAt ℝ f x)
    (hn : ∀ x < 0, f x = 0)
    (hleft : ∀ x, 0 < x → x < b → 0 ≤ deriv f x)
    (hright : ∀ x > b, 0 ≤ deriv f x) :
    ∀ x, 0 ≤ f x := by
  have hL : MonotoneOn f (Icc 0 b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 b) (hc.mono Icc_subset_Ici_self)
    · rw [interior_Icc]
      exact fun x hx => (hd x hx.1).differentiableWithinAt
    · rw [interior_Icc]
      exact fun x hx => hleft x hx.1 hx.2
  have hR : MonotoneOn f (Ici b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici b) (hc.mono (Ici_subset_Ici.mpr hb))
    · rw [interior_Ici]
      exact fun x hx => (hd x (hb.trans_lt hx)).differentiableWithinAt
    · rw [interior_Ici]
      exact hright
  intro x
  rcases le_or_gt 0 x with hx | hx
  · by_cases hxb : x ≤ b
    · exact hF0.trans (hL ⟨le_rfl,hb⟩ ⟨hx,hxb⟩ hx)
    · exact hF0.trans ((hL ⟨le_rfl,hb⟩ ⟨hb,le_rfl⟩ hb).trans
        (hR self_mem_Ici (mem_Ici.mpr (le_of_not_ge hxb)) (le_of_not_ge hxb)))
  · rw [hn x hx]

#print axioms solution
