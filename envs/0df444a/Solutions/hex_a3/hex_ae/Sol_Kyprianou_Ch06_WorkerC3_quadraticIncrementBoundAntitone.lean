-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC3.quadraticIncrementBoundAntitone
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:03:00.15897+00:00
-- url     : https://prove2.me/submissions/42791809-5d6c-4ee6-aa7d-e98967344de0

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open Filter
open scoped Topology
set_option autoImplicit false

/-- A one-sided quadratic increment estimate excludes any increase. -/
theorem solution (f : ℝ → ℝ) (K : ℝ)
    (h : ∀ a b : ℝ, 0 ≤ a → a ≤ b → f b ≤ f a + K * (b-a)^2) :
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → f b ≤ f a := by
  have hbound (n : ℕ) : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      f b ≤ f a + (K * (b-a)^2) * (1/2 : ℝ)^n := by
    induction n with
    | zero =>
      intro a b ha hab
      simpa using h a b ha hab
    | succ n ih =>
      intro a b ha hab
      let m := (a+b)/2
      have ham : a ≤ m := by dsimp [m]; linarith
      have hmb : m ≤ b := by dsimp [m]; linarith
      have h1 := ih a m ha ham
      have h2 := ih m b (ha.trans ham) hmb
      calc
        f b ≤ f m + (K * (b-m)^2) * (1/2 : ℝ)^n := h2
        _ ≤ (f a + (K * (m-a)^2) * (1/2 : ℝ)^n) +
            (K * (b-m)^2) * (1/2 : ℝ)^n := add_le_add_left h1 _
        _ = f a + (K * (b-a)^2) * (1/2 : ℝ)^(n+1) := by
          dsimp [m]
          rw [pow_succ]
          ring
  intro a b ha hab
  have hp : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hl : Tendsto (fun n : ℕ => f a + (K * (b-a)^2) * (1/2 : ℝ)^n)
      atTop (𝓝 (f a)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hp)
  exact ge_of_tendsto hl (Eventually.of_forall (fun n => hbound n a b ha hab))
