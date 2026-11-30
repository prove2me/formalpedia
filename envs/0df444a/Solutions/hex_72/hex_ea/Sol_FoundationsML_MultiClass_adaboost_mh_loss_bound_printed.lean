-- Prove2me | solution 1 for FoundationsML.MultiClass.adaboost_mh_loss_bound_printed
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:56:31.732786+00:00
-- url     : https://prove2.me/submissions/867c7170-2a17-4d20-9cc5-16176ceab8ee

import Mathlib

theorem solution : ¬ (∀ {X : Type} (k m N : ℕ) (S : Fin m → X)
    (y : Fin m → Fin k → Bool) (h : Fin N → X × Fin k → ℝ)
    (hpm : ∀ j z, h j z = 1 ∨ h j z = -1) (α : Fin N → ℝ),
    (∑ i, ∑ l,
      (if (if y i l then (1 : ℝ) else -1) ≠ ∑ j, α j * h j (S i, l) then (1 : ℝ) else 0)) ≤
      ∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l)))) := by
  intro H
  have key := H (X := Unit) 1 1 1 (fun _ => ()) (fun _ _ => true) (fun _ _ => 1)
    (fun _ _ => Or.inl rfl) (fun _ => 1 / 2)
  simp only [Fin.sum_univ_one, if_true, mul_one, one_mul] at key
  rw [if_pos (by norm_num)] at key
  have h2 : Real.exp (-(1 / 2)) < 1 := by
    have := Real.exp_lt_exp.2 (show (-(1 / 2) : ℝ) < 0 by norm_num); rwa [Real.exp_zero] at this
  linarith
