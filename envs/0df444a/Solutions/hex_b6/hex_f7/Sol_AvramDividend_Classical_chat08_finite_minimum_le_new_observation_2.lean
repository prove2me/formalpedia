-- Prove2me | solution 2 for AvramDividend.Classical.chat08_finite_minimum_le_new_observation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:11:46.229484+00:00
-- url     : https://prove2.me/submissions/a6701c1f-87e0-45da-8518-7a3e4ffc7a7f

import Mathlib.Probability.Process.Stopping

open MeasureTheory
open scoped NNReal ENNReal
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (τ : ℕ → Ω → WithTop ℝ≥0) :
    ∀ (n : ℕ) (ω : Ω),
      (Nat.rec (motive := fun _ => Ω → WithTop ℝ≥0)
        (fun _ : Ω => (⊤ : WithTop ℝ≥0))
        (fun k σ ω => min (τ k ω) (σ ω)) (n + 1)) ω ≤ τ n ω := by
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; try omega; try linarith; try positivity; try gcongr)
  | grind
  | aesop
