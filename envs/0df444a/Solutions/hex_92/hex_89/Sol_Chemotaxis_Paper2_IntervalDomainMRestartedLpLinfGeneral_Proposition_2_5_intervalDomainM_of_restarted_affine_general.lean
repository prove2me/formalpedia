-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainMRestartedLpLinfGeneral.Proposition_2_5_intervalDomainM_of_restarted_affine_general
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:47:21.049738+00:00
-- url     : https://prove2.me/submissions/ac6eb962-a04f-4c70-9160-aef7883c7e29

import Definitions.hex_c9.hex_82.Def_Chemotaxis_Paper2_IntervalDomainMLpTimeLeibniz
import Definitions.hex_a3.hex_bf.Def_Chemotaxis_Paper2_IntervalDomainMMass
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
import Theorems.hex_bf.hex_e6.Thm_Chemotaxis_Paper2_IntervalDomainMRestartedLpLinfGeneral_solutionSlice_le_of_restart_affine_lp_general

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology
namespace Chemotaxis.Paper2.IntervalDomainM
noncomputable section
theorem bddAbove_range_abs_diff_of_bddAbove
    {f g : intervalDomain.Point → ℝ}
    (hf : BddAbove (Set.range (fun x => |f x|)))
    (hg : BddAbove (Set.range (fun x => |g x|))) :
    BddAbove (Set.range (fun x => |f x - g x|)) := by
  obtain ⟨Mf, hMf⟩ := hf
  obtain ⟨Mg, hMg⟩ := hg
  refine ⟨Mf + Mg, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (abs_sub (f x) (g x)).trans
    (add_le_add (hMf ⟨x, rfl⟩) (hMg ⟨x, rfl⟩))
end
end Chemotaxis.Paper2.IntervalDomainM
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
/-- Initial trace supplies a uniform pointwise cap on a short interval. -/
theorem exists_initial_trace_pointwise_upper
    {p : CM2Params} {T : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u) :
    ∃ δ > 0, ∃ E ≥ 0, ∀ t, 0 < t → t < δ →
      ∀ x : intervalDomainPoint, u t x ≤ E := by
  obtain ⟨δ, hδ, htraceδ⟩ := htrace 1 (by norm_num)
  let δ₀ : ℝ := min δ (T / 2)
  have hδ₀ : 0 < δ₀ := lt_min hδ (half_pos hsol.1)
  have hu0bdd : BddAbove (range (fun x : intervalDomainPoint => |u₀ x|)) := by
    simpa [intervalDomainM] using hu₀.admissible.1
  obtain ⟨M₀, hM₀⟩ := hu0bdd
  have hM₀nonneg : 0 ≤ M₀ := by
    let x₀ : intervalDomainPoint := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    exact (abs_nonneg (u₀ x₀)).trans (hM₀ ⟨x₀, rfl⟩)
  let E : ℝ := M₀ + 1
  have hE : 0 ≤ E := by dsimp [E]; linarith
  refine ⟨δ₀, hδ₀, E, hE, ?_⟩
  intro t ht0 htδ₀ x
  have htδ : t < δ := htδ₀.trans_le (min_le_left _ _)
  have htT : t < T :=
    lt_of_lt_of_le htδ₀ (by dsimp [δ₀]; linarith [min_le_right δ (T / 2), hsol.1])
  have hdiffBdd := bddAbove_range_abs_diff_of_bddAbove
    (solution_slice_abs_bddAbove hsol ⟨ht0, htT⟩)
    (by (exact hu₀.admissible.1))
  have hsup : intervalDomain.supNorm (fun y => u t y - u₀ y) < 1 := by
    simpa [intervalDomainM, intervalDomain] using htraceδ t ht0 htδ
  have hdiff : |u t x - u₀ x| ≤
      intervalDomain.supNorm (fun y => u t y - u₀ y) := by
    change |u t x - u₀ x| ≤ intervalDomainSupNorm (fun y => u t y - u₀ y)
    unfold intervalDomainSupNorm
    exact le_csSup hdiffBdd ⟨x, rfl⟩
  have hu₀x : |u₀ x| ≤ M₀ := hM₀ ⟨x, rfl⟩
  have htri : u t x ≤ |u t x - u₀ x| + |u₀ x| := by
    calc
      u t x = (u t x - u₀ x) + u₀ x := by ring
      _ ≤ |u t x - u₀ x| + |u₀ x| :=
        add_le_add (le_abs_self _) (le_abs_self _)
  dsimp [E]
  linarith [lt_of_le_of_lt hdiff hsup]
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open MeasureTheory Set Filter Topology
open scoped Topology Interval ENNReal
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMRestartedLpLinfGeneral
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainRestartedLpLinf
/-- Any faithful general-`m` classical solution with one sufficiently high
finite-power bound is bounded on its whole finite classical horizon. -/
theorem boundedBefore_of_lp_restarted_affine_general
    {p : CM2Params} {T P Q : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hP : 1 < P) (hQ : 1 < Q) (hmQ : p.m * Q = P)
    (hγP : p.γ ≤ P)
    (hLp : LpPowerBoundedBefore intervalDomainM P T u) :
    IsPaper2BoundedBefore intervalDomainM T u := by
  obtain ⟨C, hpower⟩ := hLp
  obtain ⟨δ, hδ, E, hE, hearly⟩ :=
    exists_initial_trace_pointwise_upper hu₀ hsol htrace
  let w : ℝ := min (δ / 4) (1 / 2)
  have hw : 0 < w := lt_min (div_pos hδ (by norm_num)) (by norm_num)
  have hw1 : w ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have h2wδ : 2 * w < δ := by
    have := min_le_left (δ / 4) (1 / 2)
    dsimp [w]
    linarith
  let R : ℝ :=
    (fullHeatShortConstant * w ^ (-(1 / 2 : ℝ))) ^ (1 / P) *
        (C + 1) ^ (1 / P) +
      |p.χ₀| *
        (conjugateLpLinftyConstant Q *
          ((2 * p.ν * (C + 1)) * (C + 1) ^ (1 / Q)) *
          (w ^ (1 - conjugateLpLinftyTheta Q) /
            (1 - conjugateLpLinftyTheta Q))) +
      p.a * fullHeatShortConstant ^ (1 / P) * (C + 1) ^ (1 / P) *
        (w ^ (1 - 1 / (2 * P)) / (1 - 1 / (2 * P)))
  refine ⟨max E R, ?_⟩
  intro t ht0 htT
  change intervalDomainSupNorm (u t) ≤ max E R
  unfold intervalDomainSupNorm
  apply csSup_le
  · let x₀ : intervalDomainPoint := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    exact ⟨|u t x₀|, ⟨x₀, rfl⟩⟩
  intro y hy
  obtain ⟨x, rfl⟩ := hy
  change |u t x| ≤ max E R
  rw [abs_of_pos (u_pos hsol ht0 htT x)]
  by_cases htEarly : t < 2 * w
  · exact (hearly t ht0 (htEarly.trans h2wδ) x).trans (le_max_left _ _)
  · have h2wt : 2 * w ≤ t := le_of_not_gt htEarly
    let a : ℝ := t - w
    have ha : 0 < a := by dsimp [a]; linarith
    have hahT : a + w < T := by dsimp [a]; simpa using htT
    have hslice := solutionSlice_le_of_restart_affine_lp_general
      hsol ha hw.le hahT hP hQ hmQ hγP hpower hw le_rfl hw1 x.property
    have heq : intervalDomainLift (u (a + w)) x.1 = u t x := by
      dsimp [a]
      simp [intervalDomainLift]
    have hraw : u t x ≤ R := by
      rw [← heq]
      simpa [R] using hslice
    exact hraw.trans (le_max_right _ _)
end Chemotaxis.Paper2.IntervalDomainMRestartedLpLinfGeneral
end
end

open MeasureTheory Set Filter Topology
open scoped Topology Interval ENNReal
open Chemotaxis.IntervalDomain
open Chemotaxis
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainMRestartedLpLinfGeneral
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainRestartedLpLinf

theorem solution
    (p : CM2Params) : Proposition_2_5 intervalDomainM p := by
  intro u₀ hu₀ T hT u v hsol htrace P hthreshold hLp
  have hN1 : (1 : ℝ) ≤ p.N := by exact_mod_cast p.hN
  have hP : 1 < P := lt_of_le_of_lt hN1
    ((le_max_left (p.N : ℝ)
      (max (p.m * (p.N : ℝ)) (p.γ * (p.N : ℝ)))).trans_lt hthreshold)
  have hmNle : p.m ≤ p.m * (p.N : ℝ) := by
    nlinarith [p.hm, hN1]
  have hmNP : p.m * (p.N : ℝ) < P :=
    ((le_max_left (p.m * (p.N : ℝ)) (p.γ * (p.N : ℝ))).trans
      (le_max_right (p.N : ℝ)
        (max (p.m * (p.N : ℝ)) (p.γ * (p.N : ℝ))))).trans_lt hthreshold
  have hmP : p.m < P := hmNle.trans_lt hmNP
  let Q : ℝ := P / p.m
  have hQ : 1 < Q := by
    dsimp [Q]
    exact (lt_div_iff₀ p.hm).2 (by simpa [one_mul] using hmP)
  have hmQ : p.m * Q = P := by
    dsimp [Q]
    field_simp [p.hm.ne']
  have hγN : p.γ ≤ p.γ * (p.N : ℝ) := by
    nlinarith [p.hγ, hN1]
  have hγNP : p.γ * (p.N : ℝ) < P :=
    ((le_max_right (p.m * (p.N : ℝ)) (p.γ * (p.N : ℝ))).trans
      (le_max_right (p.N : ℝ)
        (max (p.m * (p.N : ℝ)) (p.γ * (p.N : ℝ))))).trans_lt hthreshold
  have hγP : p.γ ≤ P := hγN.trans hγNP.le
  exact boundedBefore_of_lp_restarted_affine_general hu₀ hsol htrace
    hP hQ hmQ hγP hLp
