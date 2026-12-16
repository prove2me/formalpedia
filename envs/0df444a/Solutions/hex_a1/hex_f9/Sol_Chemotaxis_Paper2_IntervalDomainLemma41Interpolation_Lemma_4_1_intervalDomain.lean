-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainLemma41Interpolation.Lemma_4_1_intervalDomain
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:19:17.358799+00:00
-- url     : https://prove2.me/submissions/fc35fa65-b727-4e3b-b81e-8bb7969b65c2

import Definitions.hex_85.hex_0d.Def_Chemotaxis_Paper2_IntervalDomainTheorem11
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
import Theorems.hex_ad.hex_1d.Thm_Chemotaxis_IntervalDomainExistence_IntervalAgmonInterpolation_unitIntervalPositiveAgmonInterpolation

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainTheorem11Composite
/-- Lemma 4.1 on `intervalDomain` from a solution-slice interpolation
frontier.

This proves the actual paper statement, which is quantified over classical
solution slices, without using the false global `IntervalDomainInterpolation`
premise for arbitrary positive functions. -/
theorem Lemma_4_1_intervalDomain_of_solution_interpolation_criterion
    (p : CM2Params)
    (hSlice : IntervalDomainClassicalSolutionPositiveInterpolation p) :
    Lemma_4_1 intervalDomain p := by
  intro _u₀ _hu₀ _T _hT _u _v hsol _htrace eps heps pExp hpExp
  exact hSlice hsol eps heps pExp hpExp
end Chemotaxis.Paper2.IntervalDomainTheorem11Composite
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainLemma41Interpolation
/-- The solution-slice positive interpolation frontier holds unconditionally on
the interval: every classical solution slice is positive on the closed domain
and `C²`, so the proved positive-`C²` Agmon interpolation inequality applies. -/
theorem intervalDomain_ClassicalSolutionPositiveInterpolation (p : CM2Params) :
    IntervalDomainTheorem11Composite.IntervalDomainClassicalSolutionPositiveInterpolation
      p := by
  intro T u v hsol eps heps q hq
  rcases unitIntervalPositiveAgmonInterpolation q hq eps heps with
    ⟨Ceps, hCeps_pos, hCeps⟩
  refine ⟨Ceps, hCeps_pos, ?_⟩
  intro t ht0 htT
  exact hCeps (u t)
    (fun x => hsol.u_pos_prime ht0 htT (x := x))
    ((hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).1.1)
end Chemotaxis.Paper2.IntervalDomainLemma41Interpolation
end
end

open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
open Chemotaxis
open Chemotaxis.Paper2.IntervalDomainLemma41Interpolation

theorem solution (p : CM2Params) :
    Lemma_4_1 intervalDomain p :=
  IntervalDomainTheorem11Composite.Lemma_4_1_intervalDomain_of_solution_interpolation_criterion
    p (intervalDomain_ClassicalSolutionPositiveInterpolation p)
