-- Prove2me | solution 1 for Chemotaxis.Paper2.intervalDomain_lp_logisticIntegral_le_a_energy_of_regularity
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:15:48.768793+00:00
-- url     : https://prove2.me/submissions/786a80c6-9a65-4bd2-a82d-06013e32ece1

import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Definitions.hex_ef.hex_8a.Def_Chemotaxis_Paper2_IntervalDomainEnergyStep
import Definitions.hex_cd.hex_99.Def_Chemotaxis_Paper2_IntervalDomainLpTimeLeibniz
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

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
/-- The lift of a pointwise product is the product of the lifts (everywhere on
`ℝ`). -/
theorem intervalDomainLift_mul (f g : intervalDomain.Point → ℝ) (y : ℝ) :
    intervalDomainLift (fun x => f x * g x) y
      = intervalDomainLift f y * intervalDomainLift g y := by
  unfold intervalDomainLift
  by_cases hy : y ∈ Set.Icc (0 : ℝ) 1 <;> simp [hy]
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
theorem intervalDomainLpEnergy_eq_powerEnergy_of_pos
    {q t : ℝ} {u : ℝ → intervalDomain.Point → ℝ}
    (hpos : ∀ x : intervalDomain.Point, 0 < u t x) :
    intervalDomainLpEnergy q u t = intervalDomainPowerEnergy q u t := by
  unfold intervalDomainLpEnergy intervalDomainPowerEnergy
  change intervalDomainIntegral (fun x => |u t x| ^ q) = _
  unfold intervalDomainIntegral
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [Set.uIcc_of_le (zero_le_one)] at hy
  simp [intervalDomainLift, hy, abs_of_pos (hpos ⟨y, hy⟩)]
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
theorem intervalDomain_solution_lift_u_pos
    {params : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 < intervalDomainLift (u t) y := by
  have hval :
      intervalDomainLift (u t) y = u t ⟨y, hy⟩ := by
    simp [intervalDomainLift, hy]
  rw [hval]
  exact hsol.u_pos_prime ht0 htT
theorem intervalDomainLpDiffusionTest_lift_eq_on_Icc
    {params : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    Set.EqOn
      (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t))
      (fun y =>
        (intervalDomainLift (u t) y) ^ (pExp - 2) *
          intervalDomainLift (u t) y)
      (Set.Icc (0 : ℝ) 1) := by
  intro y hy
  have hpos : 0 < u t (⟨y, hy⟩ : intervalDomain.Point) :=
    hsol.u_pos_prime (x := (⟨y, hy⟩ : intervalDomain.Point)) ht0 htT
  simp [intervalDomainLift, intervalDomainLpDiffusionTest, hy, abs_of_pos hpos]
theorem intervalDomainLpDiffusionTest_contDiffOn_two_of_regularity
    {params : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ContDiffOn ℝ 2
      (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t))
      (Set.Icc (0 : ℝ) 1) := by
  have hCu : ContDiffOn ℝ 2
      (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).1.1
  have hne :
      ∀ y ∈ Set.Icc (0 : ℝ) 1, intervalDomainLift (u t) y ≠ 0 := by
    intro y hy
    exact ne_of_gt (intervalDomain_solution_lift_u_pos hsol ht0 htT hy)
  have hpow : ContDiffOn ℝ 2
      (fun y => (intervalDomainLift (u t) y) ^ (pExp - 2))
      (Set.Icc (0 : ℝ) 1) :=
    hCu.rpow_const_of_ne hne
  have hprod : ContDiffOn ℝ 2
      (fun y =>
        (intervalDomainLift (u t) y) ^ (pExp - 2) *
          intervalDomainLift (u t) y)
      (Set.Icc (0 : ℝ) 1) :=
    hpow.mul hCu
  exact hprod.congr
    (intervalDomainLpDiffusionTest_lift_eq_on_Icc hsol ht0 htT)
theorem intervalDomainLift_reaction_continuousOn_of_regularity
    {params : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ContinuousOn
      (intervalDomainLift
        (fun x =>
          u t x * (params.a - params.b * (u t x) ^ params.α)))
      (Set.uIcc (0 : ℝ) 1) := by
  rw [Set.uIcc_of_le zero_le_one]
  have hCu : ContDiffOn ℝ 2
      (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).1.1
  have hU : ContinuousOn (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) :=
    hCu.continuousOn
  have hne :
      ∀ y ∈ Set.Icc (0 : ℝ) 1, intervalDomainLift (u t) y ≠ 0 := by
    intro y hy
    exact ne_of_gt (intervalDomain_solution_lift_u_pos hsol ht0 htT hy)
  have hpow : ContinuousOn
      (fun y => (intervalDomainLift (u t) y) ^ params.α)
      (Set.Icc (0 : ℝ) 1) :=
    hU.rpow_const (fun y hy => Or.inl (hne y hy))
  have hcomp : ContinuousOn
      (fun y =>
        intervalDomainLift (u t) y *
          (params.a - params.b * (intervalDomainLift (u t) y) ^ params.α))
      (Set.Icc (0 : ℝ) 1) :=
    hU.mul (continuousOn_const.sub (continuousOn_const.mul hpow))
  refine hcomp.congr ?_
  intro y hy
  simp [intervalDomainLift, hy]
theorem intervalDomainLift_lp_logistic_intervalIntegrable_of_regularity
    {params : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    IntervalIntegrable
      (intervalDomainLift
        (fun x =>
          intervalDomainLpDiffusionTest pExp u t x *
            (u t x * (params.a - params.b * (u t x) ^ params.α))))
      volume 0 1 := by
  have htest_cont : ContinuousOn
      (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t))
      (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact
      (intervalDomainLpDiffusionTest_contDiffOn_two_of_regularity
        hsol ht0 htT).continuousOn
  have hreact_cont :=
    intervalDomainLift_reaction_continuousOn_of_regularity
      hsol ht0 htT
  have hreact_int :
      IntervalIntegrable
        (intervalDomainLift
          (fun x =>
            u t x * (params.a - params.b * (u t x) ^ params.α)))
        volume 0 1 :=
    hreact_cont.intervalIntegrable
  have hfun :
      intervalDomainLift
          (fun x =>
            intervalDomainLpDiffusionTest pExp u t x *
              (u t x * (params.a - params.b * (u t x) ^ params.α))) =
        fun y =>
          intervalDomainLift (intervalDomainLpDiffusionTest pExp u t) y *
            intervalDomainLift
              (fun x =>
                u t x * (params.a - params.b * (u t x) ^ params.α)) y := by
    funext y
    exact intervalDomainLift_mul _ _ y
  rw [hfun]
  exact hreact_int.continuousOn_mul htest_cont
end
end Chemotaxis.Paper2
end

open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology
open Chemotaxis
open Chemotaxis.Paper2.IntervalDomainEnergyStep

theorem solution
    {params : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomainLpLogisticIntegral params pExp u t ≤
      params.a * intervalDomainLpEnergy pExp u t := by
  classical
  have hleft :
      IntervalIntegrable
        (intervalDomainLift
          (fun x =>
            intervalDomainLpDiffusionTest pExp u t x *
              (u t x * (params.a - params.b * (u t x) ^ params.α))))
        volume 0 1 :=
    intervalDomainLift_lp_logistic_intervalIntegrable_of_regularity
      hsol ht0 htT
  have hCu : ContDiffOn ℝ 2
      (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).1.1
  have hne :
      ∀ y ∈ Set.Icc (0 : ℝ) 1, intervalDomainLift (u t) y ≠ 0 := by
    intro y hy
    exact ne_of_gt (intervalDomain_solution_lift_u_pos hsol ht0 htT hy)
  have hpow_cont : ContinuousOn
      (fun y => (intervalDomainLift (u t) y) ^ pExp)
      (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact hCu.continuousOn.rpow_const (fun y hy => Or.inl (hne y hy))
  have hright : IntervalIntegrable
      (fun y => params.a * (intervalDomainLift (u t) y) ^ pExp)
      volume 0 1 :=
    hpow_cont.intervalIntegrable.const_mul _
  have hpoint : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift
          (fun x =>
            intervalDomainLpDiffusionTest pExp u t x *
              (u t x * (params.a - params.b * (u t x) ^ params.α))) y ≤
        params.a * (intervalDomainLift (u t) y) ^ pExp := by
    intro y hy
    set U : ℝ := u t (⟨y, hy⟩ : intervalDomain.Point) with hU
    have hu_pos : 0 < U := by
      rw [hU]
      exact hsol.u_pos_prime ht0 htT
    have hpow_two : U ^ (pExp - 2) * U * U = U ^ pExp := by
      calc
        U ^ (pExp - 2) * U * U = (U ^ (pExp - 2) * U) * U := by
          ring
        _ = U ^ (pExp - 1) * U := by
          congr 1
          calc
            U ^ (pExp - 2) * U =
                U ^ (pExp - 2) * U ^ (1 : ℝ) := by
                rw [Real.rpow_one]
            _ = U ^ ((pExp - 2) + 1) := by
                rw [Real.rpow_add hu_pos]
            _ = U ^ (pExp - 1) := by
                congr 1
                ring
        _ = U ^ (pExp - 1) * U ^ (1 : ℝ) := by
              rw [Real.rpow_one]
        _ = U ^ ((pExp - 1) + 1) := by
              rw [Real.rpow_add hu_pos]
        _ = U ^ pExp := by
              congr 1
              ring
    have hdrop :
        params.a - params.b * U ^ params.α ≤ params.a := by
      have hbpow : 0 ≤ params.b * U ^ params.α :=
        mul_nonneg params.hb (Real.rpow_nonneg hu_pos.le _)
      linarith
    have hpow_nonneg : 0 ≤ U ^ pExp :=
      Real.rpow_nonneg hu_pos.le _
    set R : ℝ := params.a - params.b * U ^ params.α with hR
    have hlift_eq :
        intervalDomainLift
            (fun x =>
              intervalDomainLpDiffusionTest pExp u t x *
                (u t x * (params.a - params.b * (u t x) ^ params.α))) y =
          U ^ (pExp - 2) * U * (U * R) := by
      simp only [intervalDomainLift, dif_pos hy, intervalDomainLpDiffusionTest]
      rw [← hU, abs_of_pos hu_pos, ← hR]
    calc
      intervalDomainLift
          (fun x =>
            intervalDomainLpDiffusionTest pExp u t x *
              (u t x * (params.a - params.b * (u t x) ^ params.α))) y =
          U ^ (pExp - 2) * U * (U * R) := hlift_eq
      _ = U ^ pExp * R := by
          calc
            U ^ (pExp - 2) * U * (U * R) =
                (U ^ (pExp - 2) * U * U) * R := by
                ring
            _ = U ^ pExp * R := by
                rw [hpow_two]
      _ ≤ U ^ pExp * params.a :=
          mul_le_mul_of_nonneg_left hdrop hpow_nonneg
      _ = params.a * (intervalDomainLift (u t) y) ^ pExp := by
            simp [intervalDomainLift, hy, hU]
            ring
  calc
    intervalDomainLpLogisticIntegral params pExp u t =
        ∫ y in (0 : ℝ)..1,
          intervalDomainLift
            (fun x =>
              intervalDomainLpDiffusionTest pExp u t x *
                (u t x * (params.a - params.b * (u t x) ^ params.α))) y := rfl
    _ ≤ ∫ y in (0 : ℝ)..1,
          params.a * (intervalDomainLift (u t) y) ^ pExp :=
        intervalIntegral.integral_mono_on (by norm_num) hleft hright hpoint
    _ = params.a * intervalDomainLpEnergy pExp u t := by
        rw [intervalIntegral.integral_const_mul]
        rw [intervalDomainLpEnergy_eq_powerEnergy_of_pos
          (q := pExp) (t := t) (u := u)
          (fun x => hsol.u_pos_prime (x := x) ht0 htT)]
        rfl
