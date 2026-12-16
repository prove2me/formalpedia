-- Prove2me | solution 1 for Chemotaxis.Paper2.intervalDomain_Proposition_2_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:07:05.640138+00:00
-- url     : https://prove2.me/submissions/dc2431e7-c0fe-4aeb-a762-fbea233ed87b

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Theorems.hex_b6.hex_8d.Thm_Chemotaxis_Paper2_intervalDomain_weightedGradientEstimate_of_classical_beta_explicit

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2
theorem ellipticSourceYoungConstant_pos
    (p : CM2Params) {q : ℝ} (hq : 1 < q) :
    0 < ellipticSourceYoungConstant p q := by
  simp only [ellipticSourceYoungConstant, dif_pos hq]
  exact (Classical.choose_spec
    (elliptic_source_young_exists p.hμ p.hν hq)).1
theorem intervalDomainWeightedGradientConstant_pos
    (p : CM2Params) {q : ℝ} (hq : 1 < q) :
    0 < intervalDomainWeightedGradientConstant p q := by
  unfold intervalDomainWeightedGradientConstant
  exact mul_pos (Real.rpow_pos_of_pos p.hμ _)
    (div_pos (mul_pos (by norm_num) (ellipticSourceYoungConstant_pos p hq)) p.hμ)
theorem intervalDomain_weightedGradientEstimate_of_classical_beta
    {p : CM2Params} {T q beta : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (hq : 1 < q) (hbeta : 0 ≤ beta) :
    ∃ Mstar > 0, WeightedGradientEstimate intervalDomain q beta p.γ Mstar T u v := by
  exact ⟨intervalDomainWeightedGradientConstant p q,
    intervalDomainWeightedGradientConstant_pos p hq,
    intervalDomain_weightedGradientEstimate_of_classical_beta_explicit
      hsol hq hbeta⟩
theorem intervalDomain_weightedGradientEstimate_of_classical
    {p : CM2Params} {T q : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (hq : 1 < q) :
    ∃ Mstar > 0, WeightedGradientEstimate intervalDomain q p.β p.γ Mstar T u v :=
  intervalDomain_weightedGradientEstimate_of_classical_beta hsol hq p.hβ
end Chemotaxis.Paper2
end
end

open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis

theorem solution (p : CM2Params) :
    Proposition_2_2 intervalDomain p := by
  intro T _hT u v hsol q hq
  exact intervalDomain_weightedGradientEstimate_of_classical hsol hq
