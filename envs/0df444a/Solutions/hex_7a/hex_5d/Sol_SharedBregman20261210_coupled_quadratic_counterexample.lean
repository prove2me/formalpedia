-- Prove2me | solution 1 for SharedBregman20261210.coupled_quadratic_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @Somehow
-- created : 2026-12-10T21:23:01.765372+00:00
-- url     : https://prove2.me/submissions/35894127-885d-41e9-991e-436a78bb89f6

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

private def energy (x : ℝ × ℝ) : ℝ := x.1^2 + x.2^2

private def gradient (tilt x : ℝ × ℝ) : ℝ × ℝ :=
  (2*x.1 + (4/5)*x.2 + tilt.1, (4/5)*x.1 + 5*x.2 + tilt.2)

private def step (tilt x : ℝ × ℝ) : ℝ × ℝ :=
  ((-(4/5)*x.2 - tilt.1)/2, (-(4/5)*x.1 - tilt.2)/5)

private def gradientStep (x : ℝ × ℝ) : ℝ × ℝ := (-(4/25)*x.2, -(2/5)*x.1)

private def rates (n : ℕ) : Set ℝ :=
  {r | ∃ tilt x : ℝ × ℝ, 0 < energy (gradient tilt x) ∧
    r = energy (gradient tilt ((step tilt)^[n] x)) / energy (gradient tilt x)}

private theorem gradient_step (tilt x : ℝ × ℝ) :
    gradient tilt (step tilt x) = gradientStep (gradient tilt x) := by
  apply Prod.ext <;> simp [gradient, step, gradientStep] <;> ring

private theorem gradient_step_bound (x : ℝ × ℝ) :
    energy (gradientStep x) ≤ (4/25)*energy x := by
  unfold energy gradientStep
  dsimp
  nlinarith [sq_nonneg x.2]

private theorem two_gradient_steps (x : ℝ × ℝ) :
    energy (gradientStep (gradientStep x)) = (64/15625)*energy x := by
  simp [energy, gradientStep]
  ring

theorem solution :
    let energy : ℝ × ℝ → ℝ := fun x => x.1^2 + x.2^2
    let gradient : (ℝ × ℝ) → (ℝ × ℝ) → ℝ × ℝ := fun tilt x =>
      (2*x.1 + (4/5)*x.2 + tilt.1, (4/5)*x.1 + 5*x.2 + tilt.2)
    let step : (ℝ × ℝ) → (ℝ × ℝ) → ℝ × ℝ := fun tilt x =>
      ((-(4/5)*x.2 - tilt.1)/2, (-(4/5)*x.1 - tilt.2)/5)
    let rate : ℕ → Set ℝ := fun n =>
      {r | ∃ tilt x : ℝ × ℝ, 0 < energy (gradient tilt x) ∧
        r = energy (gradient tilt ((step tilt)^[n] x)) / energy (gradient tilt x)}
    IsGreatest (rate 1) (4/25) ∧ IsGreatest (rate 2) (64/15625) ∧
      (64/15625 : ℝ) < (4/25)^2 := by
  change IsGreatest (rates 1) (4/25) ∧ IsGreatest (rates 2) (64/15625) ∧ _
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, by norm_num⟩
  · refine ⟨(1,0), (0,0), ?_, ?_⟩ <;>
      norm_num [energy, gradient, step, Function.iterate_succ_apply']
  · rintro _ ⟨tilt, x, hx, rfl⟩
    rw [Function.iterate_one, gradient_step]
    exact (div_le_iff₀ hx).2 (gradient_step_bound (gradient tilt x))
  · refine ⟨(1,0), (0,0), ?_, ?_⟩ <;>
      norm_num [energy, gradient, step, Function.iterate_succ_apply']
  · rintro _ ⟨tilt, x, hx, rfl⟩
    have hsteps : (step tilt)^[2] x = step tilt (step tilt x) := by
      simp [Function.iterate_succ_apply']
    rw [hsteps, gradient_step, gradient_step, two_gradient_steps]
    exact (div_le_iff₀ hx).2 le_rfl
