-- Prove2me | solution 1 for QuantGrav.finiteDimensional_of_cut_amplitude_bddBelow
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T22:30:57.903603+00:00
-- url     : https://prove2.me/submissions/29531c5b-10f5-47d9-96f3-cd36ce335e88

/-
Authors: Michael Basala.
Ported from QuantGrav/Diamond/ClosedCuts.lean. This port changes the imports
and the declaration names and visibility needed by Prove2Me.
https://github.com/MBasala/lean_proof_an_algebraic_quantization_of_gravity_from_the_null_cone/blob/8a53ac06c587b2d8dfe75b91751a93554640bbc5/QuantGrav/Diamond/ClosedCuts.lean#L159-L178

MIT License

Copyright (c) 2026 Michael Basala

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith

open scoped BigOperators ComplexInnerProductSpace

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

private theorem mul_card_le_sum_sq_norm (C : H →L[ℂ] K) {c : ℝ}
    (hlow : ∀ v : H, c * ‖v‖ ^ 2 ≤ ‖C v‖ ^ 2) (n : ℕ) (e : Fin n → H)
    (he : Orthonormal ℂ e) : c * n ≤ ∑ i, ‖C (e i)‖ ^ 2 := by
  calc c * n = ∑ i : Fin n, c * ‖e i‖ ^ 2 := by simp [he.1, mul_comm]
    _ ≤ ∑ i, ‖C (e i)‖ ^ 2 := Finset.sum_le_sum fun i _ => hlow (e i)

private theorem cut_amplitude_le_neg_rank (C : H →L[ℂ] K) {c γ : ℝ} (hγ : 0 ≤ γ)
    (hlow : ∀ v : H, c * ‖v‖ ^ 2 ≤ ‖C v‖ ^ 2) (n : ℕ) (e : Fin n → H) (he : Orthonormal ℂ e)
    {δ Δ : ℝ} (hΔ : Δ ≤ δ / 2 - γ) :
    (∑ i, ‖C (e i)‖ ^ 2) * (Δ - δ / 2) ≤ -(c * γ) * n := by
  have hT := mul_card_le_sum_sq_norm C hlow n e he
  have hT0 : 0 ≤ ∑ i, ‖C (e i)‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h1 : (∑ i, ‖C (e i)‖ ^ 2) * (Δ - δ / 2) ≤ (∑ i, ‖C (e i)‖ ^ 2) * (-γ) :=
    mul_le_mul_of_nonneg_left (by linarith) hT0
  have h2 : (c * n) * γ ≤ (∑ i, ‖C (e i)‖ ^ 2) * γ :=
    mul_le_mul_of_nonneg_right hT hγ
  linarith

theorem solution (C : H →L[ℂ] K) {c γ δ B : ℝ} (hc : 0 < c)
    (hγ : 0 < γ) (hlow : ∀ v : H, c * ‖v‖ ^ 2 ≤ ‖C v‖ ^ 2)
    (hcuts : ¬FiniteDimensional ℂ H → ∀ N : ℕ, ∃ (n : ℕ) (e : Fin n → H) (Δ : ℝ),
      N ≤ n ∧ Orthonormal ℂ e ∧ Δ ≤ δ / 2 - γ ∧ -B ≤ (∑ i, ‖C (e i)‖ ^ 2) * (Δ - δ / 2)) :
    FiniteDimensional ℂ H := by
  by_contra hinf
  have hcγ : 0 < c * γ := mul_pos hc hγ
  obtain ⟨N, hN⟩ := exists_nat_gt (B / (c * γ))
  obtain ⟨n, e, Δ, hNn, he, hΔ, hB⟩ := hcuts hinf N
  have h := cut_amplitude_le_neg_rank C hγ.le hlow n e he hΔ
  have hn : (N : ℝ) ≤ n := by exact_mod_cast hNn
  have h4 : B < N * (c * γ) := (div_lt_iff₀ hcγ).mp hN
  nlinarith

