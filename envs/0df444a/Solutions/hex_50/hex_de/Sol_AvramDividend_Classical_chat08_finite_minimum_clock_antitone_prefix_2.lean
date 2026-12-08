-- Prove2me | solution 2 for AvramDividend.Classical.chat08_finite_minimum_clock_antitone_prefix
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:17:49.767782+00:00
-- url     : https://prove2.me/submissions/1619e924-51eb-49b9-83a7-539ed05a22a3

import Mathlib.Probability.Process.Stopping

open MeasureTheory
open scoped NNReal ENNReal
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (τ : ℕ → Ω → WithTop ℝ≥0) :
    ∀ (n : ℕ) (ω : Ω),
      (Nat.rec (motive := fun _ => Ω → WithTop ℝ≥0) (fun _ : Ω => (⊤ : WithTop ℝ≥0))
        (fun k σ ω => min (τ k ω) (σ ω)) (n + 1)) ω ≤
      (Nat.rec (motive := fun _ => Ω → WithTop ℝ≥0) (fun _ : Ω => (⊤ : WithTop ℝ≥0))
        (fun k σ ω => min (τ k ω) (σ ω)) n) ω := by
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
