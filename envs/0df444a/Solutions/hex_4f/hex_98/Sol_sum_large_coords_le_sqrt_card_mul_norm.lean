-- Prove2me | solution 1 for sum_large_coords_le_sqrt_card_mul_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:02:53.514119+00:00
-- url     : https://prove2.me/submissions/3c4c0ddc-5de9-47f5-892b-3c9a0ff4085d

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.Nat.WithBot
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.Option
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Normed.Lp.PiLp
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber

set_option autoImplicit false
open Finset BigOperators Real MeasureTheory ProbabilityTheory
variable {d : ℕ}
theorem _root_.solution (θ : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    ∑ j ∈ largeCoords θ τ, ‖θ j‖ ≤ Real.sqrt (largeCoords θ τ).card * ‖θ‖ := by
  -- Apply Cauchy-Schwarz: ∑ 1·|θⱼ| ≤ √(∑ 1²) · √(∑ |θⱼ|²)
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt (largeCoords θ τ) (fun _ => (1 : ℝ)) (fun j => ‖θ j‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hCS
  -- Now we need √(∑_{j∈S} ‖θ j‖²) ≤ ‖θ‖
  have hsub : ∑ j ∈ largeCoords θ τ, ‖θ j‖ ^ 2 ≤ ∑ j : Fin d, ‖θ j‖ ^ 2 := by
    apply Finset.sum_le_univ_sum_of_nonneg
    intro x
    exact sq_nonneg _
  have hnorm_sq : ‖θ‖ ^ 2 = ∑ j : Fin d, ‖θ j‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq θ]
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  have hpart_le_whole : Real.sqrt (∑ j ∈ largeCoords θ τ, ‖θ j‖ ^ 2) ≤ ‖θ‖ := by
    rw [← Real.sqrt_sq (norm_nonneg θ), hnorm_sq]
    apply Real.sqrt_le_sqrt
    exact hsub
  calc ∑ j ∈ largeCoords θ τ, ‖θ j‖
      ≤ Real.sqrt ↑(largeCoords θ τ).card * Real.sqrt (∑ j ∈ largeCoords θ τ, ‖θ j‖ ^ 2) := hCS
    _ ≤ Real.sqrt ↑(largeCoords θ τ).card * ‖θ‖ := by
        apply mul_le_mul_of_nonneg_left hpart_le_whole
        exact Real.sqrt_nonneg _
