-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainMContinuation.intervalDomainClassicalRegularity_of_strict_subhorizons
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:06:48.704674+00:00
-- url     : https://prove2.me/submissions/f7c9248d-9636-4a87-9d28-9d8c22903f4d

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

open Filter Topology Set
open Chemotaxis
open Chemotaxis.Paper2
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainPoint intervalDomainLift intervalDomainM intervalDomainClassicalRegularity)

theorem solution
    {T : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (_hT : 0 < T)
    (hsub : ∀ S, 0 < S → S < T →
      intervalDomainClassicalRegularity S u v) :
    intervalDomainClassicalRegularity T u v := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have ht0' : 0 < t := ht.1
    have htT' : t < T := ht.2
    let S : ℝ := (t + T) / 2
    have hS0 : 0 < S := by dsimp [S]; linarith
    have htS : t < S := by dsimp [S]; linarith
    have hST : S < T := by dsimp [S]; linarith
    exact (hsub S hS0 hST).1 t ⟨ht.1, htS⟩
  · intro x t ht
    have ht0' : 0 < t := ht.1
    have htT' : t < T := ht.2
    let S : ℝ := (t + T) / 2
    have hS0 : 0 < S := by dsimp [S]; linarith
    have htS : t < S := by dsimp [S]; linarith
    have hST : S < T := by dsimp [S]; linarith
    have hregS := hsub S hS0 hST
    refine ⟨(hregS.2.1 x t ⟨ht.1, htS⟩).1, ?_, ?_⟩
    · apply continuousOn_of_locally_continuousOn
      intro s hs
      have hs0' : 0 < s := hs.1
      have hsT' : s < T := hs.2
      let R : ℝ := (s + T) / 2
      have hR0 : 0 < R := by dsimp [R]; linarith
      have hsR : s < R := by dsimp [R]; linarith
      have hRT : R < T := by dsimp [R]; linarith
      refine ⟨Set.Ioo (0 : ℝ) R, isOpen_Ioo, ⟨hs.1, hsR⟩, ?_⟩
      exact (((hsub R hR0 hRT).2.1 x s ⟨hs.1, hsR⟩).2.1).mono
        Set.inter_subset_right
    · apply continuousOn_of_locally_continuousOn
      intro s hs
      have hs0' : 0 < s := hs.1
      have hsT' : s < T := hs.2
      let R : ℝ := (s + T) / 2
      have hR0 : 0 < R := by dsimp [R]; linarith
      have hsR : s < R := by dsimp [R]; linarith
      have hRT : R < T := by dsimp [R]; linarith
      refine ⟨Set.Ioo (0 : ℝ) R, isOpen_Ioo, ⟨hs.1, hsR⟩, ?_⟩
      exact (((hsub R hR0 hRT).2.1 x s ⟨hs.1, hsR⟩).2.2).mono
        Set.inter_subset_right
  · constructor
    · apply continuousOn_of_locally_continuousOn
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      have ht0' : 0 < t := ht.1
      have htT' : t < T := ht.2
      let S : ℝ := (t + T) / 2
      have hS0 : 0 < S := by dsimp [S]; linarith
      have htS : t < S := by dsimp [S]; linarith
      have hST : S < T := by dsimp [S]; linarith
      refine ⟨Set.Ioo (0 : ℝ) S ×ˢ Set.univ,
        isOpen_Ioo.prod isOpen_univ, ⟨⟨ht.1, htS⟩, Set.mem_univ _⟩, ?_⟩
      apply ((hsub S hS0 hST).2.2.1.1).mono
      rintro ⟨s, y⟩ ⟨⟨_hsT, hy⟩, hsS, _⟩
      exact ⟨hsS, hy⟩
    · apply continuousOn_of_locally_continuousOn
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      have ht0' : 0 < t := ht.1
      have htT' : t < T := ht.2
      let S : ℝ := (t + T) / 2
      have hS0 : 0 < S := by dsimp [S]; linarith
      have htS : t < S := by dsimp [S]; linarith
      have hST : S < T := by dsimp [S]; linarith
      refine ⟨Set.Ioo (0 : ℝ) S ×ˢ Set.univ,
        isOpen_Ioo.prod isOpen_univ, ⟨⟨ht.1, htS⟩, Set.mem_univ _⟩, ?_⟩
      apply ((hsub S hS0 hST).2.2.1.2).mono
      rintro ⟨s, y⟩ ⟨⟨_hsT, hy⟩, hsS, _⟩
      exact ⟨hsS, hy⟩
  · intro t ht
    have ht0' : 0 < t := ht.1
    have htT' : t < T := ht.2
    let S : ℝ := (t + T) / 2
    have hS0 : 0 < S := by dsimp [S]; linarith
    have htS : t < S := by dsimp [S]; linarith
    have hST : S < T := by dsimp [S]; linarith
    exact (hsub S hS0 hST).2.2.2.1 t ⟨ht.1, htS⟩
  · intro t ht
    have ht0' : 0 < t := ht.1
    have htT' : t < T := ht.2
    let S : ℝ := (t + T) / 2
    have hS0 : 0 < S := by dsimp [S]; linarith
    have htS : t < S := by dsimp [S]; linarith
    have hST : S < T := by dsimp [S]; linarith
    exact (hsub S hS0 hST).2.2.2.2.1 t ⟨ht.1, htS⟩
  · constructor
    · apply continuousOn_of_locally_continuousOn
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      have ht0' : 0 < t := ht.1
      have htT' : t < T := ht.2
      let S : ℝ := (t + T) / 2
      have hS0 : 0 < S := by dsimp [S]; linarith
      have htS : t < S := by dsimp [S]; linarith
      have hST : S < T := by dsimp [S]; linarith
      refine ⟨Set.Ioo (0 : ℝ) S ×ˢ Set.univ,
        isOpen_Ioo.prod isOpen_univ, ⟨⟨ht.1, htS⟩, Set.mem_univ _⟩, ?_⟩
      apply ((hsub S hS0 hST).2.2.2.2.2.1.1).mono
      rintro ⟨s, y⟩ ⟨⟨_hsT, hy⟩, hsS, _⟩
      exact ⟨hsS, hy⟩
    · apply continuousOn_of_locally_continuousOn
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      have ht0' : 0 < t := ht.1
      have htT' : t < T := ht.2
      let S : ℝ := (t + T) / 2
      have hS0 : 0 < S := by dsimp [S]; linarith
      have htS : t < S := by dsimp [S]; linarith
      have hST : S < T := by dsimp [S]; linarith
      refine ⟨Set.Ioo (0 : ℝ) S ×ˢ Set.univ,
        isOpen_Ioo.prod isOpen_univ, ⟨⟨ht.1, htS⟩, Set.mem_univ _⟩, ?_⟩
      apply ((hsub S hS0 hST).2.2.2.2.2.1.2).mono
      rintro ⟨s, y⟩ ⟨⟨_hsT, hy⟩, hsS, _⟩
      exact ⟨hsS, hy⟩
  · constructor
    · apply continuousOn_of_locally_continuousOn
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      have ht0' : 0 < t := ht.1
      have htT' : t < T := ht.2
      let S : ℝ := (t + T) / 2
      have hS0 : 0 < S := by dsimp [S]; linarith
      have htS : t < S := by dsimp [S]; linarith
      have hST : S < T := by dsimp [S]; linarith
      refine ⟨Set.Ioo (0 : ℝ) S ×ˢ Set.univ,
        isOpen_Ioo.prod isOpen_univ, ⟨⟨ht.1, htS⟩, Set.mem_univ _⟩, ?_⟩
      apply ((hsub S hS0 hST).2.2.2.2.2.2.1).mono
      rintro ⟨s, y⟩ ⟨⟨_hsT, hy⟩, hsS, _⟩
      exact ⟨hsS, hy⟩
    · apply continuousOn_of_locally_continuousOn
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      have ht0' : 0 < t := ht.1
      have htT' : t < T := ht.2
      let S : ℝ := (t + T) / 2
      have hS0 : 0 < S := by dsimp [S]; linarith
      have htS : t < S := by dsimp [S]; linarith
      have hST : S < T := by dsimp [S]; linarith
      refine ⟨Set.Ioo (0 : ℝ) S ×ˢ Set.univ,
        isOpen_Ioo.prod isOpen_univ, ⟨⟨ht.1, htS⟩, Set.mem_univ _⟩, ?_⟩
      apply ((hsub S hS0 hST).2.2.2.2.2.2.2).mono
      rintro ⟨s, y⟩ ⟨⟨_hsT, hy⟩, hsS, _⟩
      exact ⟨hsS, hy⟩
