-- Prove2me | solution 1 for Chemotaxis.Paper1.uniformMovingFrameConvergence_of_weightedL2_of_spatialModulus_of_leftTail
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:38:52.716216+00:00
-- url     : https://prove2.me/submissions/dfd3f187-875c-4695-9698-83ba19c0f630

import Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
import Definitions.hex_42.hex_c8.Def_Chemotaxis_Paper1_WaveStabilityUpgrade
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
 lemma interval_constant_integral
    {a b C : ℝ} (hab : a ≤ b) :
    ∫ _x : ℝ in Set.Icc a b, C = C * (b - a) := by
  simp [hab, mul_comm]
end Chemotaxis.Paper1
end
end

open Filter Topology MeasureTheory
open Chemotaxis
open Chemotaxis.Paper1

theorem solution
    {η c : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hη : 0 < η) (hc : 0 ≤ c)
    (henergy_int : EventuallyIntegrableMovingFrameEnergy η c u U)
    (hweighted : WeightedL2MovingFrameConvergence η c u U)
    (hmod : EventuallyUniformMovingFrameSpatialModulus c u U)
    (hleft : UniformMovingFrameLeftTailConvergence c u U) :
    UniformMovingFrameConvergence c u U := by
  intro ε hε
  obtain ⟨δ, hδ, Tmod, hmod_event⟩ := hmod (ε / 2) (by positivity)
  obtain ⟨R, Tleft, hleft_event⟩ := hleft ε hε
  let r : ℝ := δ / 2
  let C : ℝ := Real.exp (2 * η * (-R - r)) * (ε / 2) ^ 2
  let K : ℝ := C * (2 * r)
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have hrδ : r < δ := by
    dsimp [r]
    linarith
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hK : 0 < K := by
    dsimp [K]
    positivity
  have hweighted' :
      Tendsto
        (fun t : ℝ => ∫ x : ℝ,
          Real.exp (2 * η * x) * |movingFrameError c u U t x| ^ 2)
        atTop (𝓝 0) := by
    simpa [WeightedL2MovingFrameConvergence, movingFrameError] using hweighted
  have hsmall : ∀ᶠ t in atTop,
      (∫ x : ℝ,
        Real.exp (2 * η * x) * |movingFrameError c u U t x| ^ 2) < K :=
    hweighted' (Iio_mem_nhds hK)
  obtain ⟨Tenergy, henergy⟩ :=
    (eventually_atTop.1 (henergy_int.and hsmall))
  refine ⟨max 0 (max Tmod (max Tleft Tenergy)), ?_⟩
  intro t x ht
  have ht0 : 0 ≤ t := le_trans (le_max_left _ _) ht
  have htmod : Tmod ≤ t :=
    le_trans (le_max_left Tmod (max Tleft Tenergy))
      (le_trans (le_max_right 0 _) ht)
  have htleft : Tleft ≤ t :=
    le_trans (le_trans (le_max_left Tleft Tenergy)
      (le_max_right Tmod _)) (le_trans (le_max_right 0 _) ht)
  have htenergy : Tenergy ≤ t :=
    le_trans (le_trans (le_max_right Tleft Tenergy)
      (le_max_right Tmod _)) (le_trans (le_max_right 0 _) ht)
  obtain ⟨hint, hsmall_t⟩ := henergy t htenergy
  by_contra hnot
  have hxe : ε ≤ |movingFrameError c u U t x| := le_of_not_gt hnot
  have hxframe : -R < x - c * t := by
    by_contra hnotframe
    have htail := hleft_event t x htleft (le_of_not_gt hnotframe)
    linarith
  have hct : 0 ≤ c * t := mul_nonneg hc ht0
  have hxbase : -R < x := by linarith
  have hpointwise : ∀ y ∈ Set.Icc (x - r) (x + r),
      C ≤ Real.exp (2 * η * y) * |movingFrameError c u U t y| ^ 2 := by
    intro y hy
    have hxy : |x - y| ≤ r := by
      rw [abs_le]
      constructor <;> linarith [hy.1, hy.2]
    have hnear := hmod_event t x y htmod (hxy.trans_lt hrδ)
    have htriangle :
        |movingFrameError c u U t x| ≤
          |movingFrameError c u U t x - movingFrameError c u U t y| +
            |movingFrameError c u U t y| := by
      calc
        |movingFrameError c u U t x| =
            |(movingFrameError c u U t x - movingFrameError c u U t y) +
              movingFrameError c u U t y| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have hey : ε / 2 < |movingFrameError c u U t y| := by
      linarith
    have hybase : -R - r ≤ y := by
      linarith [hy.1]
    have hweight :
        Real.exp (2 * η * (-R - r)) ≤ Real.exp (2 * η * y) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left hybase (by positivity)
    have hsquare :
        (ε / 2) ^ 2 ≤ |movingFrameError c u U t y| ^ 2 := by
      nlinarith [abs_nonneg (movingFrameError c u U t y)]
    dsimp [C]
    exact mul_le_mul hweight hsquare (sq_nonneg _) (Real.exp_pos _).le
  have hconst_int : IntegrableOn (fun _y : ℝ => C) (Set.Icc (x - r) (x + r)) := by
    exact integrableOn_const (by simp [Real.volume_Icc])
  have hrestricted_int :
      IntegrableOn
        (fun y : ℝ =>
          Real.exp (2 * η * y) * |movingFrameError c u U t y| ^ 2)
        (Set.Icc (x - r) (x + r)) :=
    hint.integrableOn
  have hlower_restricted :
      (∫ _y : ℝ in Set.Icc (x - r) (x + r), C) ≤
        ∫ y : ℝ in Set.Icc (x - r) (x + r),
          Real.exp (2 * η * y) * |movingFrameError c u U t y| ^ 2 :=
    MeasureTheory.setIntegral_mono_on hconst_int hrestricted_int
      measurableSet_Icc hpointwise
  have hrestricted_global :
      (∫ y : ℝ in Set.Icc (x - r) (x + r),
          Real.exp (2 * η * y) * |movingFrameError c u U t y| ^ 2) ≤
        ∫ y : ℝ,
          Real.exp (2 * η * y) * |movingFrameError c u U t y| ^ 2 := by
    exact MeasureTheory.setIntegral_le_integral hint
      (Eventually.of_forall fun y =>
        mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have hinterval :
      (∫ _y : ℝ in Set.Icc (x - r) (x + r), C) = K := by
    rw [interval_constant_integral]
    · dsimp [K]
      ring
    · linarith
  rw [hinterval] at hlower_restricted
  exact (not_lt_of_ge (hlower_restricted.trans hrestricted_global)) hsmall_t
