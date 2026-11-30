-- Prove2me | solution 1 for NullConeLastCut.finite_dimensional_of_recovering_gram_comparison
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-29T22:01:07.391722+00:00
-- url     : https://prove2.me/submissions/853b8ee8-cafb-497a-8292-30b1ef702398
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_e5.hex_a9.Thm_NullConeLastCut_uniform_signed_cut_lower_bound
import Theorems.hex_e2.hex_63.Thm_NullConeLastCut_finite_dimensional_of_uniform_signed_cut_bound
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Finite

open Filter
open scoped BigOperators Topology
open scoped Matrix MatrixOrder ComplexOrder

theorem solution
    {E H Cycle : Type*} [AddCommGroup E] [Module ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [DecidableEq Cycle] [Nonempty Cycle]
    (kept : ℕ → Finset Cycle) (column : ℕ → Cycle → H) (exactColumn : Cycle → H)
    (X : H →L[ℂ] H)
    (size : ℕ → ℕ) (A S : (n : ℕ) → Matrix (Fin (size n)) (Fin (size n)) ℂ)
    (α β ρ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (orthogonal : ∀ n c d, c ≠ d → inner ℂ (column n c) (column n d) = 0)
    (recovers : ∀ c, Tendsto (fun n => if c ∈ kept n then column n c else 0)
      atTop (𝓝 (exactColumn c)))
    (mass : ∀ n, (∑ c ∈ kept n, ‖column n c‖ ^ 2) = (A n).trace.re)
    (positiveA : ∀ n, 0 ≤ A n) (contractionA : ∀ n, A n ≤ 1)
    (nonzeroA : ∀ n, 0 < (A n).trace.re) (positiveS : ∀ n, 0 ≤ S n)
    (lower : ∀ n, α • S n ≤ A n) (upper : ∀ n, A n ≤ β • S n)
    (regular : ∀ n, ρ * (S n).trace.re ^ 2 ≤ ((S n) ^ 2).trace.re)
    {margin : ℝ} (positive : 0 < margin)
    (infinitely_many_cycles : ¬ FiniteDimensional ℂ E → Infinite Cycle)
    (negative_growth : ¬ FiniteDimensional ℂ E → ∀ P : Finset Cycle, P.Nonempty →
      (inner ℂ (∑ c ∈ P, exactColumn c) (X (∑ c ∈ P, exactColumn c))).re ≤
        -margin * (P.card : ℝ)) : FiniteDimensional ℂ E := by
  obtain ⟨L, hL⟩ := NullConeLastCut.uniform_signed_cut_lower_bound
    kept column exactColumn X size A S α β ρ hα hβ hρ orthogonal recovers mass
    positiveA contractionA nonzeroA positiveS lower upper regular
  exact NullConeLastCut.finite_dimensional_of_uniform_signed_cut_bound (H := E)
    (fun P => (inner ℂ (∑ c ∈ P, exactColumn c) (X (∑ c ∈ P, exactColumn c))).re)
    positive infinitely_many_cycles negative_growth hL
