-- Prove2me | solution 1 for l1pmf_second_moment_coord
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:01:26.927533+00:00
-- url     : https://prove2.me/submissions/f9ad8374-4798-452c-ae7a-d72c3f56bbb0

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
import Theorems.hex_50.hex_c2.Thm_sgn_sq

set_option autoImplicit false
open Finset BigOperators Real MeasureTheory ProbabilityTheory
variable {d : ℕ}
theorem _root_.solution (θ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    (hθ : l1norm θ ≤ R) (j : Fin d) :
    ∫ o, ((vecθ θ R o) j) ^ 2 ∂(l1pmf θ R hθ).toMeasure = R * ‖θ j‖ := by
  classical
  -- compute by finite sum, only the j term contributes
  rw [PMF.integral_eq_sum]
  rw [Fintype.sum_option]
  -- The none term contributes 0^2 = 0
  simp only [vecθ, WithLp.ofLp_zero, Pi.zero_apply, sq]
  -- Handle EuclideanSpace.single_apply
  simp only [PiLp.single_apply, ite_mul, mul_ite, mul_zero, zero_mul, smul_ite, smul_zero]
  -- Simplify nested if with same condition
  have hsum_simp : ∀ x, (if j = x then (if j = x then ((l1pmf θ R hθ) (some x)).toReal •
      (R * sgn (θ x) * (R * sgn (θ x))) else 0) else 0) =
      (if j = x then ((l1pmf θ R hθ) (some x)).toReal • (R * sgn (θ x) * (R * sgn (θ x))) else 0) := by
    intro x; split_ifs <;> rfl
  simp only [hsum_simp]
  rw [Finset.sum_ite_eq Finset.univ j (fun x => _ • ((R * sgn (θ x)) * (R * sgn (θ x))))]
  simp only [Finset.mem_univ, ite_true]
  -- Simplify (R * sgn(θ j))^2 = R^2
  have hsgn_sq : (R * sgn (θ j)) * (R * sgn (θ j)) = R ^ 2 := by
    rw [← sq, mul_pow, sgn_sq, mul_one]
  rw [hsgn_sq]
  -- Simplify PMF value
  simp only [l1pmf, PMF.ofFintype_apply]
  have hnorm_nonneg : 0 ≤ ‖θ j‖ := norm_nonneg _
  have hpos : 0 ≤ ‖θ j‖ / R := div_nonneg hnorm_nonneg (le_of_lt hR)
  rw [ENNReal.toReal_ofReal hpos]
  rw [Real.norm_eq_abs, smul_eq_mul]
  field_simp
  ring
