-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomain_entropyTimeTerm_eq_lp_one_sub_zero
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:15:49.919266+00:00
-- url     : https://prove2.me/submissions/936d7d88-46f2-45f0-b96d-e3293fb0d94d

import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Definitions.hex_ef.hex_8a.Def_Chemotaxis_Paper2_IntervalDomainEnergyStep
import Definitions.hex_6a.hex_e0.Def_Chemotaxis_Paper2_IntervalDomainMass
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.GeomSum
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
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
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
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open Chemotaxis.IntervalDomain MeasureTheory
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
/-- A jointly-continuous space-time field on the open-time/closed-space slab,
restricted to a fixed interior time, is continuous in space on `[0,1]`. -/
theorem intervalDomain_continuousOn_timeSlice
    {g : ℝ → ℝ → ℝ} {T t : ℝ}
    (hg : ContinuousOn (Function.uncurry g)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1))
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ContinuousOn (fun x => g t x) (Set.Icc (0 : ℝ) 1) := by
  have hmap : ContinuousOn (fun x : ℝ => (t, x)) (Set.Icc (0 : ℝ) 1) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hsub : Set.MapsTo (fun x : ℝ => (t, x)) (Set.Icc (0 : ℝ) 1)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    fun x hx => Set.mk_mem_prod ht hx
  exact hg.comp hmap hsub
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology Interval
namespace Chemotaxis.Paper3
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
theorem entropyLpTest_one {U : ℝ} (hU : 0 < U) :
    |U| ^ ((1 : ℝ) - 2) * U = 1 := by
  rw [abs_of_pos hU]
  norm_num [Real.rpow_neg_one]
  exact inv_mul_cancel₀ hU.ne'
theorem entropyLpTest_zero {U : ℝ} (hU : 0 < U) :
    |U| ^ ((0 : ℝ) - 2) * U = 1 / U := by
  rw [abs_of_pos hU]
  norm_num
  field_simp [hU.ne']
end
end Chemotaxis.Paper3
end

open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology Interval
open Chemotaxis
open Chemotaxis.Paper3
open Chemotaxis.Paper2.IntervalDomainEnergyStep

theorem solution
    {p : CM2Params} {T t uStar : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : Chemotaxis.Paper2.IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomain.integral (fun x =>
        (1 - uStar / u t x) * intervalDomain.timeDeriv u t x) =
      intervalDomain.integral
          (intervalDomainLpEnergyWeightedTimeTerm 1 u t) -
        uStar * intervalDomain.integral
          (intervalDomainLpEnergyWeightedTimeTerm 0 u t) := by
  let U : ℝ → ℝ := intervalDomainLift (u t)
  let Ut : ℝ → ℝ :=
    Chemotaxis.Paper2.intervalDomainMassTimeDerivIntegrand u t
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hUcont : ContinuousOn U (Set.Icc (0 : ℝ) 1) := by
    simpa [U] using
      (hsol.regularity.2.2.2.2.1 t ht).1.1.continuousOn
  have hUtJoint : ContinuousOn
      (Function.uncurry
        (Chemotaxis.Paper2.intervalDomainMassTimeDerivIntegrand u))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    hsol.regularity.2.2.2.2.2.1.1
  have hUtcont : ContinuousOn Ut (Set.Icc (0 : ℝ) 1) := by
    simpa [Ut] using
      Chemotaxis.Paper2.intervalDomain_continuousOn_timeSlice hUtJoint ht
  have hUpos : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < U y := by
    intro y hy
    simpa [U, intervalDomainLift, hy] using
      hsol.u_pos_prime (x := (⟨y, hy⟩ : intervalDomain.Point)) ht0 htT
  have hUt_eq (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
      Ut y = intervalDomain.timeDeriv u t ⟨y, hy⟩ := by
    dsimp [Ut]
    unfold Chemotaxis.Paper2.intervalDomainMassTimeDerivIntegrand
    have hlift : ∀ r : ℝ, intervalDomainLift (u r) y = u r ⟨y, hy⟩ := by
      intro r
      simp [intervalDomainLift, hy]
    rw [show (fun r : ℝ => intervalDomainLift (u r) y) =
      fun r => u r ⟨y, hy⟩ from funext hlift]
    rfl
  have htestCont (q : ℝ) : ContinuousOn
      (fun y => U y ^ (q - 2) * U y * Ut y) (Set.Icc (0 : ℝ) 1) :=
    (((hUcont.rpow_const
      (fun y hy => Or.inl (ne_of_gt (hUpos y hy)))).mul hUcont).mul hUtcont)
  have hleftCont : ContinuousOn
      (fun y => (1 - uStar / U y) * Ut y) (Set.Icc (0 : ℝ) 1) :=
    (continuousOn_const.sub
      (continuousOn_const.div hUcont
        (fun y hy => ne_of_gt (hUpos y hy)))).mul hUtcont
  have hleftLiftCont : ContinuousOn
      (intervalDomainLift (fun x =>
        (1 - uStar / u t x) * intervalDomain.timeDeriv u t x))
      (Set.Icc (0 : ℝ) 1) := by
    refine hleftCont.congr ?_
    intro y hy
    simp only [intervalDomainLift, hy, dif_pos]
    rw [hUt_eq y hy]
    simp [U, intervalDomainLift, hy]
  have hlpLiftCont (q : ℝ) : ContinuousOn
      (intervalDomainLift (intervalDomainLpEnergyWeightedTimeTerm q u t))
      (Set.Icc (0 : ℝ) 1) := by
    refine (htestCont q).congr ?_
    intro y hy
    simp only [intervalDomainLift, hy, dif_pos,
      intervalDomainLpEnergyWeightedTimeTerm]
    rw [hUt_eq y hy]
    have huPos : 0 < u t ⟨y, hy⟩ := by
      simpa [U, intervalDomainLift, hy] using hUpos y hy
    simp [U, intervalDomainLift, hy, abs_of_pos huPos]
  have hleftInt : IntervalIntegrable
      (intervalDomainLift (fun x =>
        (1 - uStar / u t x) * intervalDomain.timeDeriv u t x)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le zero_le_one] using hleftLiftCont
  have hOneInt : IntervalIntegrable
      (intervalDomainLift (intervalDomainLpEnergyWeightedTimeTerm 1 u t))
      volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le zero_le_one] using hlpLiftCont 1
  have hZeroInt : IntervalIntegrable
      (intervalDomainLift (intervalDomainLpEnergyWeightedTimeTerm 0 u t))
      volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le zero_le_one] using hlpLiftCont 0
  change (∫ y in (0 : ℝ)..1,
      intervalDomainLift (fun x =>
        (1 - uStar / u t x) * intervalDomain.timeDeriv u t x) y) =
    (∫ y in (0 : ℝ)..1,
      intervalDomainLift (intervalDomainLpEnergyWeightedTimeTerm 1 u t) y) -
      uStar * (∫ y in (0 : ℝ)..1,
        intervalDomainLift (intervalDomainLpEnergyWeightedTimeTerm 0 u t) y)
  rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_sub hOneInt (hZeroInt.const_mul uStar)]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [Set.uIcc_of_le zero_le_one] at hy
  simp only [intervalDomainLift, hy, dif_pos,
    intervalDomainLpEnergyWeightedTimeTerm]
  have huPos : 0 < u t ⟨y, hy⟩ := by
    simpa [U, intervalDomainLift, hy] using hUpos y hy
  rw [show |u t ⟨y, hy⟩| ^ ((1 : ℝ) - 2) * u t ⟨y, hy⟩ = 1 from
      entropyLpTest_one huPos,
    show |u t ⟨y, hy⟩| ^ ((0 : ℝ) - 2) * u t ⟨y, hy⟩ =
        1 / u t ⟨y, hy⟩ from entropyLpTest_zero huPos]
  ring
