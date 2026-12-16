-- Prove2me | solution 1 for Sublemma.MO.mo_331760
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:47:32.319859+00:00
-- url     : https://prove2.me/submissions/3cd7c37e-29fd-486f-ba0a-db6edee77188

import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

theorem solution :
    ∃ P Q : ℝ → ℝ,
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, P x ≠ 0 ∧ (P x - x)^2 + 1 = x^2 + 1) ∧
      (∀ x ∈ Set.Ioo (1/2 : ℝ) 1, Q x ≠ 0 ∧ (Q x - x)^2 + 1 = x^2 + 1 ∧
        x^2 + 1 > (1 - x)^2 + 1 ∧ P x = Q x) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) (1/2), Q x ≠ 1 ∧
        (Q x - x)^2 + 1 = (1 - x)^2 + 1 ∧
        x^2 + 1 < (1 - x)^2 + 1 ∧ P x ≠ Q x) ∧
      (Set.Ioo (1/2 : ℝ) 1).Infinite ∧
      Set.InjOn (fun x : ℝ => x^2 + 1) (Set.Ioo (1/2 : ℝ) 1) := by
  refine ⟨fun x => 2 * x, fun x => if (1 : ℝ) / 2 < x then 2 * x else 2 * x - 1,
    ?_, ?_, ?_, Set.Ioo_infinite (by norm_num), ?_⟩
  · intro x hx
    exact ⟨mul_ne_zero two_ne_zero hx.1.ne', by ring⟩
  · intro x hx
    simp only [if_pos hx.1]
    refine ⟨by linarith [hx.1], by ring, ?_, trivial⟩
    nlinarith [hx.1]
  · intro x hx
    simp only [if_neg hx.2.le.not_gt]
    refine ⟨by linarith [hx.2], by ring, ?_, by linarith⟩
    nlinarith [hx.2]
  · intro x hx y hy he
    have h : (x - y) * (x + y) = 0 := by nlinarith only [he]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by linarith [hx.1, hy.1]))
