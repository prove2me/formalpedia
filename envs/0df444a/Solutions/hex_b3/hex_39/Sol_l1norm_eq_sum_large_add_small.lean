-- Prove2me | solution 1 for l1norm_eq_sum_large_add_small
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:01:27.956526+00:00
-- url     : https://prove2.me/submissions/17b985cb-5c59-4923-a235-37183dcea91f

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
    l1norm θ = ∑ j ∈ largeCoords θ τ, ‖θ j‖ + ∑ j ∈ (largeCoords θ τ)ᶜ, ‖θ j‖ := by
  unfold l1norm largeCoords
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => τ < ‖θ j‖) (fun j => ‖θ j‖)]
  simp only [Finset.compl_filter]
