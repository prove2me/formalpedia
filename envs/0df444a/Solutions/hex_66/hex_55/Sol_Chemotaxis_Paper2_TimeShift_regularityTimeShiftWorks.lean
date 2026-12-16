-- Prove2me | solution 1 for Chemotaxis.Paper2.TimeShift.regularityTimeShiftWorks
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:15:50.890016+00:00
-- url     : https://prove2.me/submissions/02f3bbd2-1c66-4221-a46a-267963816468

import Definitions.hex_ba.hex_b6.Def_Chemotaxis_Paper2_IntervalDomainTimeShift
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
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Tannery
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
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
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
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis
open Chemotaxis.Paper2.TimeShift

theorem solution : RegularityTimeShiftWorks := by
  intro T u v hreg τ hτ_pos hτ_lt
  obtain ⟨h3, h4, h5, h6, h7, h8, h9⟩ := hreg
  -- Membership translation: t ∈ Ioo 0 (T-τ) → t+τ ∈ Ioo 0 T
  have mem_shift : ∀ t, t ∈ Set.Ioo (0 : ℝ) (T - τ) → t + τ ∈ Set.Ioo (0 : ℝ) T := by
    intro t ht; exact ⟨by linarith [ht.1, hτ_pos], by linarith [ht.2]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (3) Spatial C² on Ioo 0 1
    intro t ht
    exact h3 (t + τ) (mem_shift t ht)
  · -- (4) Closed-domain time C¹
    intro x t ht
    obtain ⟨⟨hdiffU, hdiffV⟩, hcontU, hcontV⟩ := h4 x (t + τ) (mem_shift t ht)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · -- DifferentiableAt u-shift: goal has (fun s => u(s+τ) x) by beta
      exact differentiableAt_comp_add_const.mpr hdiffU
    · exact differentiableAt_comp_add_const.mpr hdiffV
    · -- ContinuousOn deriv of u-shift
      -- goal: ContinuousOn (fun s => deriv (fun r => u(r+τ) x) s) (Ioo 0 (T-τ))
      -- by beta reduction from (fun r => (fun t' x' => u(t'+τ) x') r x)
      change ContinuousOn (fun s => deriv (fun r => u (r + τ) x) s) (Set.Ioo 0 (T - τ))
      rw [funext (fun s => deriv_comp_add_const (f := fun r => u r x) (a := τ) s)]
      exact hcontU.comp (continuous_add_const τ).continuousOn
        (fun t' ht' => mem_shift t' ht')
    · change ContinuousOn (fun s => deriv (fun r => v (r + τ) x) s) (Set.Ioo 0 (T - τ))
      rw [funext (fun s => deriv_comp_add_const (f := fun r => v r x) (a := τ) s)]
      exact hcontV.comp (continuous_add_const τ).continuousOn
        (fun t' ht' => mem_shift t' ht')
  · -- (5) Joint ∂ₜ continuity on Ioo 0 (T-τ) ×ˢ Ioo 0 1
    obtain ⟨hjU, hjV⟩ := h5
    refine ⟨?_, ?_⟩
    · -- u: goal is ContinuousOn (uncurry (fun t x => deriv(fun s => lift(u(s+τ)) x) t)) S
      change ContinuousOn
        (Function.uncurry (fun (t : ℝ) (x : ℝ) =>
          deriv (fun s : ℝ => intervalDomainLift (u (s + τ)) x) t))
        (Set.Ioo 0 (T - τ) ×ˢ Set.Ioo 0 1)
      have heq : (Function.uncurry (fun (t : ℝ) (x : ℝ) =>
              deriv (fun s : ℝ => intervalDomainLift (u (s + τ)) x) t)) =
            (Function.uncurry (fun (t : ℝ) (x : ℝ) =>
              deriv (fun s : ℝ => intervalDomainLift (u s) x) t)) ∘ Prod.map (· + τ) id := by
        ext ⟨t, x⟩
        simp only [Function.uncurry]
        exact deriv_comp_add_const (f := fun s => intervalDomainLift (u s) x) (a := τ) t
      rw [heq]
      exact hjU.comp (Continuous.continuousOn (by fun_prop))
        (fun ⟨t, x⟩ ⟨ht, hx⟩ => ⟨mem_shift t ht, hx⟩)
    · change ContinuousOn
        (Function.uncurry (fun (t : ℝ) (x : ℝ) =>
          deriv (fun s : ℝ => intervalDomainLift (v (s + τ)) x) t))
        (Set.Ioo 0 (T - τ) ×ˢ Set.Ioo 0 1)
      have heq : (Function.uncurry (fun (t : ℝ) (x : ℝ) =>
              deriv (fun s : ℝ => intervalDomainLift (v (s + τ)) x) t)) =
            (Function.uncurry (fun (t : ℝ) (x : ℝ) =>
              deriv (fun s : ℝ => intervalDomainLift (v s) x) t)) ∘ Prod.map (· + τ) id := by
        ext ⟨t, x⟩
        simp only [Function.uncurry]
        exact deriv_comp_add_const (f := fun s => intervalDomainLift (v s) x) (a := τ) t
      rw [heq]
      exact hjV.comp (Continuous.continuousOn (by fun_prop))
        (fun ⟨t, x⟩ ⟨ht, hx⟩ => ⟨mem_shift t ht, hx⟩)
  · -- (6) Interior Neumann
    intro t ht; exact h6 (t + τ) (mem_shift t ht)
  · -- (7) Closed spatial C² + endpoint Neumann
    intro t ht; exact h7 (t + τ) (mem_shift t ht)
  · -- (8) Closed-slab ∂ₜ continuity on Ioo 0 (T-τ) ×ˢ Icc 0 1
    obtain ⟨hjU, hjV⟩ := h8
    refine ⟨?_, ?_⟩
    · change ContinuousOn
        (Function.uncurry (fun (t : ℝ) (x : ℝ) =>
          deriv (fun s : ℝ => intervalDomainLift (u (s + τ)) x) t))
        (Set.Ioo 0 (T - τ) ×ˢ Set.Icc 0 1)
      have heq : (Function.uncurry (fun (t : ℝ) (x : ℝ) =>
              deriv (fun s : ℝ => intervalDomainLift (u (s + τ)) x) t)) =
            (Function.uncurry (fun (t : ℝ) (x : ℝ) =>
              deriv (fun s : ℝ => intervalDomainLift (u s) x) t)) ∘ Prod.map (· + τ) id := by
        ext ⟨t, x⟩
        simp only [Function.uncurry]
        exact deriv_comp_add_const (f := fun s => intervalDomainLift (u s) x) (a := τ) t
      rw [heq]
      exact hjU.comp (Continuous.continuousOn (by fun_prop))
        (fun ⟨t, x⟩ ⟨ht, hx⟩ => ⟨mem_shift t ht, hx⟩)
    · change ContinuousOn
        (Function.uncurry (fun (t : ℝ) (x : ℝ) =>
          deriv (fun s : ℝ => intervalDomainLift (v (s + τ)) x) t))
        (Set.Ioo 0 (T - τ) ×ˢ Set.Icc 0 1)
      have heq : (Function.uncurry (fun (t : ℝ) (x : ℝ) =>
              deriv (fun s : ℝ => intervalDomainLift (v (s + τ)) x) t)) =
            (Function.uncurry (fun (t : ℝ) (x : ℝ) =>
              deriv (fun s : ℝ => intervalDomainLift (v s) x) t)) ∘ Prod.map (· + τ) id := by
        ext ⟨t, x⟩
        simp only [Function.uncurry]
        exact deriv_comp_add_const (f := fun s => intervalDomainLift (v s) x) (a := τ) t
      rw [heq]
      exact hjV.comp (Continuous.continuousOn (by fun_prop))
        (fun ⟨t, x⟩ ⟨ht, hx⟩ => ⟨mem_shift t ht, hx⟩)
  · -- (9) Closed-slab solution continuity on Ioo 0 (T-τ) ×ˢ Icc 0 1
    obtain ⟨hjU, hjV⟩ := h9
    refine ⟨?_, ?_⟩
    · change ContinuousOn
        (Function.uncurry (fun (t : ℝ) (x : ℝ) => intervalDomainLift (u (t + τ)) x))
        (Set.Ioo 0 (T - τ) ×ˢ Set.Icc 0 1)
      have heq : (Function.uncurry (fun (t : ℝ) (x : ℝ) => intervalDomainLift (u (t + τ)) x)) =
            (Function.uncurry (fun (t : ℝ) (x : ℝ) => intervalDomainLift (u t) x)) ∘
            Prod.map (· + τ) id := by
        ext ⟨t, x⟩; simp [Function.uncurry, Prod.map]
      rw [heq]
      exact hjU.comp (Continuous.continuousOn (by fun_prop))
        (fun ⟨t, x⟩ ⟨ht, hx⟩ => ⟨mem_shift t ht, hx⟩)
    · change ContinuousOn
        (Function.uncurry (fun (t : ℝ) (x : ℝ) => intervalDomainLift (v (t + τ)) x))
        (Set.Ioo 0 (T - τ) ×ˢ Set.Icc 0 1)
      have heq : (Function.uncurry (fun (t : ℝ) (x : ℝ) => intervalDomainLift (v (t + τ)) x)) =
            (Function.uncurry (fun (t : ℝ) (x : ℝ) => intervalDomainLift (v t) x)) ∘
            Prod.map (· + τ) id := by
        ext ⟨t, x⟩; simp [Function.uncurry, Prod.map]
      rw [heq]
      exact hjV.comp (Continuous.continuousOn (by fun_prop))
        (fun ⟨t, x⟩ ⟨ht, hx⟩ => ⟨mem_shift t ht, hx⟩)
