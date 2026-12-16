-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainM.chemical_gradient_abs_le_of_lp
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:01:52.834634+00:00
-- url     : https://prove2.me/submissions/a64336da-d600-4190-81d1-c41d047986cd

import Definitions.hex_24.hex_4d.Def_Chemotaxis_Paper2_IntervalDomainMRestartSources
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

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain
open Filter
open Topology
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainLpMonotonicity
lemma rpow_le_one_add_rpow_of_nonneg_of_le
    {a p q : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) (hpq : p ≤ q) :
    a ^ p ≤ a ^ q + 1 := by
  by_cases ha_le_one : a ≤ 1
  · have hle_one : a ^ p ≤ 1 := Real.rpow_le_one ha ha_le_one hp
    have hq_nonneg : 0 ≤ a ^ q := Real.rpow_nonneg ha q
    linarith
  · have hone_le : 1 ≤ a := le_of_not_ge ha_le_one
    have hpq_pow : a ^ p ≤ a ^ q :=
      Real.rpow_le_rpow_of_exponent_le hone_le hpq
    linarith
end Chemotaxis.Paper2.IntervalDomainLpMonotonicity
end
end

section
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
/-- Rewrite a subtype power integral as the corresponding lift power integral. -/
theorem intervalDomain_integral_rpow_eq_lift_integral
    {q : ℝ} {f : intervalDomain.Point → ℝ} :
    intervalDomain.integral (fun x => f x ^ q) =
      ∫ y in (0 : ℝ)..1, (intervalDomainLift f y) ^ q := by
  change (∫ y in (0 : ℝ)..1,
      intervalDomainLift (fun x : intervalDomain.Point => f x ^ q) y) =
    ∫ y in (0 : ℝ)..1, (intervalDomainLift f y) ^ q
  refine intervalIntegral.integral_congr ?_
  intro y hy
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hy
  simp [intervalDomainLift, hyIcc]
end Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
end
end

section
open Chemotaxis.IntervalDomain MeasureTheory
open Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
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
open Chemotaxis.IntervalDomain MeasureTheory
open Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open scoped Topology
namespace Chemotaxis.Paper2.IntervalDomainM
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
theorem power_continuousOn_timeSlice
    {p : CM2Params} {T q t : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ContinuousOn (fun y => (intervalDomainLift (u t) y) ^ q)
      (Set.Icc (0 : ℝ) 1) := by
  have hU := intervalDomain_continuousOn_timeSlice
    hsol.regularity.2.2.2.2.2.2.1 ht
  exact hU.rpow_const (fun y hy => Or.inl (ne_of_gt (by
    let x : intervalDomain.Point := ⟨y, hy⟩
    have hpos : 0 < u t x := u_pos hsol ht.1 ht.2 x
    simpa [intervalDomainLift, hy] using hpos)))
end
end Chemotaxis.Paper2.IntervalDomainM
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology
namespace Chemotaxis.Paper2.IntervalDomainM
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
theorem solution_lift_pos_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (u t) x := by
  intro x hx
  exact (u_pos hsol ht.1 ht.2 ⟨x, hx⟩).trans_eq
    (intervalDomainLift_apply_of_mem (u t) hx).symm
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
open Chemotaxis.IntervalNeumannFullKernel (intervalNeumannFullKernel intervalFullSemigroupOperator)
open Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation (intervalDomain_integral_rpow_eq_lift_integral) in
/-- A higher finite-power bound controls the chemical source power on the
unit interval. -/
theorem solution_gamma_integral_le_of_lp
    {p : CM2Params} {T t pExp C : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hγp : p.γ ≤ pExp)
    (hpower : intervalDomainM.integral (fun z => (u t z) ^ pExp) ≤ C) :
    (∫ y in (0 : ℝ)..1, intervalDomainLift (u t) y ^ p.γ) ≤ C + 1 := by
  have hγ_int : IntervalIntegrable
      (fun y => intervalDomainLift (u t) y ^ p.γ) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact power_continuousOn_timeSlice (q := p.γ) hsol ⟨ht0, htT⟩
  have hp_int : IntervalIntegrable
      (fun y => intervalDomainLift (u t) y ^ pExp) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact power_continuousOn_timeSlice (q := pExp) hsol ⟨ht0, htT⟩
  have hpoint : ∀ y ∈ Icc (0 : ℝ) 1,
      intervalDomainLift (u t) y ^ p.γ ≤
        intervalDomainLift (u t) y ^ pExp + 1 := by
    intro y hy
    exact Chemotaxis.Paper2.IntervalDomainLpMonotonicity.rpow_le_one_add_rpow_of_nonneg_of_le
      (solution_lift_pos_Icc hsol ⟨ht0, htT⟩ y hy).le p.hγ.le hγp
  have hmono := intervalIntegral.integral_mono_on
    (by norm_num : (0 : ℝ) ≤ 1) hγ_int
    (hp_int.add intervalIntegrable_const) hpoint
  have hsplit :
      (∫ y in (0 : ℝ)..1, intervalDomainLift (u t) y ^ pExp + 1) =
        (∫ y in (0 : ℝ)..1, intervalDomainLift (u t) y ^ pExp) + 1 := by
    rw [intervalIntegral.integral_add hp_int intervalIntegrable_const,
      intervalIntegral.integral_const]
    norm_num [smul_eq_mul]
  rw [hsplit] at hmono
  have hp_eq :
      (∫ y in (0 : ℝ)..1, intervalDomainLift (u t) y ^ pExp) =
        intervalDomainM.integral (fun z => (u t z) ^ pExp) := by
    change (∫ y in (0 : ℝ)..1, intervalDomainLift (u t) y ^ pExp) =
      intervalDomain.integral (fun z => (u t z) ^ pExp)
    exact (intervalDomain_integral_rpow_eq_lift_integral).symm
  rw [hp_eq] at hmono
  linarith
/-- Integrating the elliptic equation and using the two Neumann endpoints
identifies the chemical mass with the source mass. -/
theorem chemical_mass_identity
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    p.μ * (∫ y in (0 : ℝ)..1, intervalDomainLift (v t) y) =
      p.ν * (∫ y in (0 : ℝ)..1,
        intervalDomainLift (u t) y ^ p.γ) := by
  have hgrad := restartChemGrad_eq_deriv
    (p := p) (T := T) (a := t) (h := (0 : ℝ)) (r := 0) (x := 1)
    hsol ht0 (by norm_num) (by simpa) (by norm_num) (by norm_num)
  have hneu : deriv (intervalDomainLift (v t)) 1 = 0 := by
    simpa using
      (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).2.2.2
  have hgrad' : restartChemGrad p t 0 u v 0 1 =
      deriv (intervalDomainLift (v t)) 1 := by
    simpa using hgrad
  have hrawClamp :
      (∫ y in (0 : ℝ)..1,
        (p.μ * intervalDomainLift (v t) (clamp01 y) -
          p.ν * intervalDomainLift (u t) (clamp01 y) ^ p.γ)) = 0 := by
    rw [hneu] at hgrad'
    simpa [restartChemGrad, restartChemRhs, restartField,
      restartTimeClamp, clamp01] using hgrad'
  have hraw :
      (∫ y in (0 : ℝ)..1,
        (p.μ * intervalDomainLift (v t) y -
          p.ν * intervalDomainLift (u t) y ^ p.γ)) = 0 := by
    have heq : (∫ y in (0 : ℝ)..1,
        (p.μ * intervalDomainLift (v t) y -
          p.ν * intervalDomainLift (u t) y ^ p.γ)) =
      ∫ y in (0 : ℝ)..1,
        (p.μ * intervalDomainLift (v t) (clamp01 y) -
          p.ν * intervalDomainLift (u t) (clamp01 y) ^ p.γ) := by
      refine intervalIntegral.integral_congr (fun y hy => ?_)
      have hyIcc : y ∈ Icc (0 : ℝ) 1 := by
        simpa [Set.uIcc_of_le zero_le_one] using hy
      rw [clamp01_eq_self hyIcc]
    rw [heq]
    exact hrawClamp
  have hv_int : IntervalIntegrable (intervalDomainLift (v t)) volume 0 1 :=
    by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le zero_le_one]
      exact (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).2.1.continuousOn
  have huγ_int : IntervalIntegrable
      (fun y => intervalDomainLift (u t) y ^ p.γ) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact power_continuousOn_timeSlice (q := p.γ) hsol ⟨ht0, htT⟩
  rw [intervalIntegral.integral_sub (hv_int.const_mul p.μ)
      (huγ_int.const_mul p.ν),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hraw
  linarith
end Chemotaxis.Paper2.IntervalDomainM
end
end

open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalNeumannFullKernel (intervalNeumannFullKernel intervalFullSemigroupOperator)

theorem solution
    {p : CM2Params} {T t pExp C x : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (hx : x ∈ Icc (0 : ℝ) 1)
    (hγp : p.γ ≤ pExp)
    (hpower : intervalDomainM.integral (fun z => (u t z) ^ pExp) ≤ C) :
    |deriv (intervalDomainLift (v t)) x| ≤ 2 * p.ν * (C + 1) := by
  let U : ℝ → ℝ := intervalDomainLift (u t)
  let V : ℝ → ℝ := intervalDomainLift (v t)
  have hgrad := restartChemGrad_eq_deriv
    (p := p) (T := T) (a := t) (h := (0 : ℝ)) (r := 0) (x := x)
    hsol ht0 (by norm_num) (by simpa) (by norm_num) hx
  have hreprClamp :
      (∫ y in (0 : ℝ)..x,
        (p.μ * V (clamp01 y) - p.ν * U (clamp01 y) ^ p.γ)) =
        deriv V x := by
    simpa [restartChemGrad, restartChemRhs, restartField,
      restartTimeClamp, clamp01_eq_self hx, U, V] using hgrad
  have hrepr :
      (∫ y in (0 : ℝ)..x, (p.μ * V y - p.ν * U y ^ p.γ)) =
        deriv V x := by
    have heq : (∫ y in (0 : ℝ)..x,
        (p.μ * V y - p.ν * U y ^ p.γ)) =
      ∫ y in (0 : ℝ)..x,
        (p.μ * V (clamp01 y) - p.ν * U (clamp01 y) ^ p.γ) := by
      refine intervalIntegral.integral_congr (fun y hy => ?_)
      have hyIcc : y ∈ Icc (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le hx.1] at hy
        exact ⟨hy.1, hy.2.trans hx.2⟩
      rw [clamp01_eq_self hyIcc]
    rw [heq]
    exact hreprClamp
  have hVnonneg : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ V y := by
    intro y hy
    simpa [V, intervalDomainLift, hy] using
      hsol.v_nonneg ht0 htT (x := (⟨y, hy⟩ : intervalDomainPoint))
  have hUnonneg : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ U y := by
    intro y hy
    exact (by simpa [U, intervalDomainLift, hy] using
      (u_pos hsol ht0 htT (⟨y, hy⟩ : intervalDomainPoint)).le)
  have hVcont : ContinuousOn V (Icc (0 : ℝ) 1) := by
    simpa [V] using
      (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).2.1.continuousOn
  have hUγcont : ContinuousOn (fun y => U y ^ p.γ) (Icc (0 : ℝ) 1) := by
    simpa [U] using power_continuousOn_timeSlice (q := p.γ) hsol ⟨ht0, htT⟩
  have hV_int : IntervalIntegrable V volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact hVcont
  have hUγ_int : IntervalIntegrable (fun y => U y ^ p.γ) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact hUγcont
  have hsum_int : IntervalIntegrable
      (fun y => p.μ * V y + p.ν * U y ^ p.γ) volume 0 1 :=
    (hV_int.const_mul p.μ).add (hUγ_int.const_mul p.ν)
  have hsum_nonneg : ∀ᵐ y ∂volume.restrict (Ioc (0 : ℝ) 1),
      0 ≤ p.μ * V y + p.ν * U y ^ p.γ := by
    refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
    filter_upwards with y hy
    have hyIcc : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
    exact add_nonneg (mul_nonneg p.hμ.le (hVnonneg y hyIcc))
      (mul_nonneg p.hν.le (Real.rpow_nonneg (hUnonneg y hyIcc) _))
  have habsPoint : ∀ y ∈ Icc (0 : ℝ) x,
      |p.μ * V y - p.ν * U y ^ p.γ| ≤
        p.μ * V y + p.ν * U y ^ p.γ := by
    intro y hy
    have hyIcc : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.trans hx.2⟩
    have ha : 0 ≤ p.μ * V y := mul_nonneg p.hμ.le (hVnonneg y hyIcc)
    have hb : 0 ≤ p.ν * U y ^ p.γ :=
      mul_nonneg p.hν.le (Real.rpow_nonneg (hUnonneg y hyIcc) p.γ)
    simpa [abs_of_nonneg ha, abs_of_nonneg hb] using
      (abs_sub (p.μ * V y) (p.ν * U y ^ p.γ))
  have habs_int_x : IntervalIntegrable
      (fun y => |p.μ * V y - p.ν * U y ^ p.γ|) volume 0 x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx.1]
    exact (((continuousOn_const.mul hVcont).sub
      (continuousOn_const.mul hUγcont)).abs).mono
        (Icc_subset_Icc le_rfl hx.2)
  have hsum_int_x : IntervalIntegrable
      (fun y => p.μ * V y + p.ν * U y ^ p.γ) volume 0 x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx.1]
    exact ((continuousOn_const.mul hVcont).add
      (continuousOn_const.mul hUγcont)).mono
        (Icc_subset_Icc le_rfl hx.2)
  rw [← hrepr]
  calc
    |∫ y in (0 : ℝ)..x, (p.μ * V y - p.ν * U y ^ p.γ)| ≤
        ∫ y in (0 : ℝ)..x, |p.μ * V y - p.ν * U y ^ p.γ| :=
      intervalIntegral.abs_integral_le_integral_abs hx.1
    _ ≤ ∫ y in (0 : ℝ)..x, (p.μ * V y + p.ν * U y ^ p.γ) := by
      exact intervalIntegral.integral_mono_on hx.1
        habs_int_x hsum_int_x habsPoint
    _ ≤ ∫ y in (0 : ℝ)..1, (p.μ * V y + p.ν * U y ^ p.γ) :=
      intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2 hsum_nonneg hsum_int
    _ = 2 * p.ν * (∫ y in (0 : ℝ)..1, U y ^ p.γ) := by
      rw [intervalIntegral.integral_add (hV_int.const_mul p.μ)
          (hUγ_int.const_mul p.ν),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      have hmass := chemical_mass_identity hsol ht0 htT
      simp only [U, V] at hmass ⊢
      linarith
    _ ≤ 2 * p.ν * (C + 1) := by
      have hγ := solution_gamma_integral_le_of_lp hsol ht0 htT hγp hpower
      simpa [U] using mul_le_mul_of_nonneg_left hγ (mul_nonneg (by norm_num) p.hν.le)
