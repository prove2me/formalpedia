-- Prove2me | solution 1 for FoundationsML.ModelSelection.exp_phi_loss_pointwise_min
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:27:06.077821+00:00
-- url     : https://prove2.me/submissions/9a73b251-7dc5-4c43-b6c5-34f86d014a82

import Mathlib

theorem solution (η : ℝ) (h0 : 0 < η) (h1 : η < 1) :
    (∀ u : ℝ, 2 * Real.sqrt (η * (1 - η)) ≤ η * Real.exp (-u) + (1 - η) * Real.exp u) ∧
      η * Real.exp (-(Real.log (η / (1 - η)) / 2)) +
          (1 - η) * Real.exp (Real.log (η / (1 - η)) / 2) = 2 * Real.sqrt (η * (1 - η)) := by
  have hq : 0 < 1 - η := by linarith
  refine ⟨fun u => ?_, ?_⟩
  · set a := η * Real.exp (-u)
    set b := (1 - η) * Real.exp u
    have ha : 0 < a := by positivity
    have hb : 0 < b := by positivity
    have hab : a * b = η * (1 - η) := by
      simp only [a, b]
      have : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
      calc η * Real.exp (-u) * ((1 - η) * Real.exp u)
          = η * (1 - η) * (Real.exp (-u) * Real.exp u) := by ring
        _ = η * (1 - η) := by rw [this, mul_one]
    rw [← hab]
    have hs := Real.sqrt_nonneg (a * b)
    have hsq := Real.sq_sqrt (mul_pos ha hb).le
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b), Real.sq_sqrt ha.le, Real.sq_sqrt hb.le,
      Real.sqrt_mul ha.le b, Real.sqrt_nonneg a, Real.sqrt_nonneg b]
  · set t := Real.log (η / (1 - η)) / 2
    have hr : 0 < η / (1 - η) := div_pos h0 hq
    have he : Real.exp t = Real.sqrt (η / (1 - η)) := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_log hr, ← Real.exp_mul]
      congr 1
      simp only [t]; ring
    have hne : Real.exp (-t) = 1 / Real.sqrt (η / (1 - η)) := by
      rw [Real.exp_neg, he, one_div]
    rw [hne, he]
    have hsr : 0 < Real.sqrt (η / (1 - η)) := Real.sqrt_pos.mpr hr
    have key : Real.sqrt (η / (1 - η)) * Real.sqrt (η * (1 - η)) = η := by
      rw [← Real.sqrt_mul hr.le]
      rw [show η / (1 - η) * (η * (1 - η)) = η ^ 2 by field_simp]
      exact Real.sqrt_sq h0.le
    have key2 : (1 - η) * Real.sqrt (η / (1 - η)) = Real.sqrt (η * (1 - η)) := by
      rw [show η * (1 - η) = (1 - η) ^ 2 * (η / (1 - η)) by field_simp,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq.le]
    field_simp
    nlinarith [key, key2]
