-- Prove2me | solution 1 for Noba2021.Bridges.discountedStepFromUniformGenerator
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:48:34.471367+00:00
-- url     : https://prove2.me/submissions/8db26614-c315-4e5e-aab4-836b7d243efe

import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem solution (T w : ℝ → ℝ) (q δ e C : ℝ) (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (he : 0 ≤ e) (hC : 0 ≤ C) (hmin : ∀ x ≥ 0, -C ≤ w x)
    (hApprox : ∀ x ≥ 0, T x-w x ≤ δ*(q*w x+e)) :
    let E := δ*e + C*(Real.exp (q*δ)-(1+q*δ))
    0 ≤ E ∧ ∀ x ≥ 0, T x ≤ Real.exp (q*δ)*(w x+E) := by
  intro E
  have hk : q*δ + 1 ≤ Real.exp (q*δ) := Real.add_one_le_exp _
  have hqd : 0 ≤ q*δ := mul_nonneg hq hδ
  have hm : 0 ≤ Real.exp (q*δ) - (1+q*δ) := by linarith
  have hE : 0 ≤ E := by positivity
  refine ⟨hE, fun x hx => ?_⟩
  have h1 := hApprox x hx
  have h2 := hmin x hx
  have hwC : 0 ≤ w x + C := by linarith
  have hk1 : 0 ≤ Real.exp (q*δ) - 1 := by linarith
  simp only [E]
  nlinarith [mul_nonneg hm hwC, mul_nonneg hk1 (mul_nonneg hδ he),
    mul_nonneg hk1 (mul_nonneg hC hm)]
