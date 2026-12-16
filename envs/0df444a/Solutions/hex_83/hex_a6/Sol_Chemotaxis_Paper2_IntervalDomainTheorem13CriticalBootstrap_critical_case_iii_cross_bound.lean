-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainTheorem13CriticalBootstrap.critical_case_iii_cross_bound
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:38:46.85307+00:00
-- url     : https://prove2.me/submissions/ac22bb75-f0a7-4d4a-af4c-732767de000a

import Definitions.hex_cf.hex_3b.Def_Chemotaxis_Paper2_IntervalDomainMCriticalLpSeed
import Definitions.hex_43.hex_08.Def_Chemotaxis_Paper2_IntervalDomainMFlux
import Definitions.hex_57.hex_db.Def_Chemotaxis_Paper2_IntervalDomainMLpEnergy
import Definitions.hex_a3.hex_bf.Def_Chemotaxis_Paper2_IntervalDomainMMass
import Definitions.hex_15.hex_15.Def_Chemotaxis_Paper2_IntervalDomainTheorem13CriticalSeed
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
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
import Mathlib.Analysis.InnerProductSpace.NormPow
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
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation
import Theorems.hex_48.hex_de.Thm_Chemotaxis_Paper2_IntervalDomainM_elliptic_multiplier_ibp_identity_eta
import Theorems.hex_7c.hex_dc.Thm_Chemotaxis_Paper2_IntervalDomainTheorem13CriticalSeed_critical_weighted_gradient_moment_le_paperMstar

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Filter Topology
namespace Chemotaxis.Paper2
noncomputable section
lemma Psi_beta_zero :
    Psi_beta 0 = 0 := by
  norm_num [Psi_beta]
lemma Psi_beta_eq_beta_mul_Theta_beta {beta : ℝ} (hbeta : 0 < beta) :
    Psi_beta beta = beta * Theta_beta beta := by
  have hden_pos : 0 < 1 + beta := by linarith
  unfold Psi_beta Theta_beta
  rw [Real.div_rpow hbeta.le hden_pos.le]
  rw [show 1 + beta = beta + 1 by ring]
  rw [Real.rpow_add_one hbeta.ne' beta]
  have hden_nonneg : 0 ≤ beta + 1 := by linarith
  rw [Real.rpow_neg hden_nonneg]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos (by linarith : 0 < beta + 1) (beta + 1))]
end
end Chemotaxis.Paper2
end

section
open MeasureTheory intervalIntegral Filter
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open scoped Topology BigOperators
namespace Chemotaxis.Paper2
noncomputable section
/-- Convert an interval-domain power integral to the raw lift integral. -/
theorem intervalDomain_integral_power_lift
    {f : intervalDomainPoint → ℝ} {a : ℝ} :
    intervalDomain.integral (fun x => f x ^ a) =
      ∫ y in (0 : ℝ)..1, intervalDomainLift f y ^ a := by
  change intervalDomainIntegral (fun x => f x ^ a) =
    ∫ y in (0 : ℝ)..1, intervalDomainLift f y ^ a
  rw [intervalDomainIntegral]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hy
  simp [intervalDomainLift, hy]
end
end Chemotaxis.Paper2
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
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainTheorem13StrongLogisticConstruction
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainEnergyStep
/-- Division form of the weighted signal-gradient integral. -/
theorem descentVGradient_eq_div
    {p : CM2Params} {T t r eta : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    descentVGradient r eta u v t =
      ∫ x in (0 : ℝ)..1,
        intervalDomainLift (u t) x ^ r *
          (|deriv (intervalDomainLift (v t)) x| ^ 2 /
            (1 + intervalDomainLift (v t) x) ^ eta) := by
  unfold descentVGradient
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le zero_le_one] at hx
  have hbase : 0 < 1 + intervalDomainLift (v t) x := by
    have hv := lift_v_nonneg_Icc hsol ht0 htT x hx
    linarith
  change intervalDomainLift (u t) x ^ r *
      |deriv (intervalDomainLift (v t)) x| ^ 2 *
        (1 + intervalDomainLift (v t) x) ^ (-eta) =
    intervalDomainLift (u t) x ^ r *
      (|deriv (intervalDomainLift (v t)) x| ^ 2 /
        (1 + intervalDomainLift (v t) x) ^ eta)
  rw [Real.rpow_neg hbase.le]
  simp only [div_eq_mul_inv]
  ring
/-- The signed cross term is the elliptic multiplier's signed mixed term at
`r = P + m - 1`. -/
theorem lpSignedCrossIntegralM_eq_descentSignedMixed
    {p : CM2Params} {T t P : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    lpSignedCrossIntegralM p P u v t =
      descentSignedMixed (P + p.m - 1) p.β u v t := by
  unfold lpSignedCrossIntegralM descentSignedMixed
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le zero_le_one] at hx
  have hbase : 0 < 1 + intervalDomainLift (v t) x := by
    have hv := lift_v_nonneg_Icc hsol ht0 htT x hx
    linarith
  change intervalDomainLift (u t) x ^ (P + p.m - 2) *
      deriv (intervalDomainLift (u t)) x *
        deriv (intervalDomainLift (v t)) x /
          (1 + intervalDomainLift (v t) x) ^ p.β =
    intervalDomainLift (u t) x ^ (P + p.m - 1 - 1) *
      deriv (intervalDomainLift (u t)) x *
        deriv (intervalDomainLift (v t)) x *
          (1 + intervalDomainLift (v t) x) ^ (-p.β)
  rw [Real.rpow_neg hbase.le]
  simp only [div_eq_mul_inv]
  ring_nf
/-- A nonnegative denominator weight can only decrease a positive power
moment because the chemical signal is nonnegative. -/
theorem weighted_u_power_le_unweighted
    {p : CM2Params} {T t r beta : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (hbeta : 0 ≤ beta) :
    (∫ x in (0 : ℝ)..1,
      intervalDomainLift (u t) x ^ r *
        (1 + intervalDomainLift (v t) x) ^ (-beta)) ≤
      ∫ x in (0 : ℝ)..1, intervalDomainLift (u t) x ^ r := by
  have ht : t ∈ Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hUcont := solution_lift_continuousOn_Icc hsol ht
  have hVcont := (hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn
  have hdInt : IntervalIntegrable (fun x =>
      intervalDomainLift (u t) x ^ r *
        (1 + intervalDomainLift (v t) x) ^ (-beta)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact (hUcont.rpow_const (fun x hx => Or.inl
      (ne_of_gt (solution_lift_pos_Icc hsol ht x hx)))).mul
        ((continuousOn_const.add hVcont).rpow_const (fun x hx => Or.inl
          (ne_of_gt (show 0 < 1 + intervalDomainLift (v t) x by
            linarith [lift_v_nonneg_Icc hsol ht0 htT x hx]))))
  have huInt : IntervalIntegrable
      (fun x => intervalDomainLift (u t) x ^ r) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact hUcont.rpow_const (fun x hx => Or.inl
      (ne_of_gt (solution_lift_pos_Icc hsol ht x hx)))
  exact intervalIntegral.integral_mono_on (by norm_num) hdInt huInt
    (fun x hx => by
      have hu : 0 ≤ intervalDomainLift (u t) x ^ r :=
        Real.rpow_nonneg (solution_lift_pos_Icc hsol ht x hx).le _
      have hw : (1 + intervalDomainLift (v t) x) ^ (-beta) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos
          (by linarith [lift_v_nonneg_Icc hsol ht0 htT x hx]) (by linarith)
      simpa using mul_le_mul_of_nonneg_left hw hu)
end Chemotaxis.Paper2.IntervalDomainTheorem13StrongLogisticConstruction
end
end

open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis
open Chemotaxis.Paper2
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.Paper2.IntervalDomainTheorem13CriticalConstants
open Chemotaxis.Paper2.IntervalDomainTheorem13CriticalSeed
open Chemotaxis.Paper2.IntervalDomainTheorem13StrongLogisticConstruction

theorem solution
    {p : CM2Params} {T P : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hchi : 0 < p.χ₀) (hbeta : 0 ≤ p.β)
    (hcrit : p.α = p.m + p.γ - 1) (hP : 1 < P) :
    ∀ t, 0 < t → t < T →
      p.χ₀ * (P - 1) * lpSignedCrossIntegralM p P u v t ≤
        criticalCaseIIICoefficient p P *
          intervalDomain.integral (fun x => (u t x) ^ (P + p.α)) := by
  let r : ℝ := P + p.m - 1
  let s : ℝ := P + p.α
  let q : ℝ := s / p.γ
  let k : ℝ := p.χ₀ * (P - 1) / r
  have hP0 : 0 < P := zero_lt_one.trans hP
  have hr : 0 < r := by dsimp [r]; linarith [p.hm]
  have hs : 0 < s := by dsimp [s]; linarith [p.hα]
  have hrs : s = r + p.γ := by dsimp [s, r]; linarith
  have hq : 1 < q := by
    dsimp [q]
    rw [one_lt_div p.hγ, hrs]
    linarith
  have hk : 0 ≤ k := by
    dsimp [k]
    exact div_nonneg (mul_nonneg hchi.le (sub_pos.mpr hP).le) hr.le
  intro t ht0 htT
  let Z : ℝ := ∫ x in (0 : ℝ)..1, intervalDomainLift (u t) x ^ s
  let S : ℝ := descentSignedMixed r p.β u v t
  let J : ℝ := descentVGradient r (p.β + 1) u v t
  let Aell : ℝ := ∫ x in (0 : ℝ)..1,
    intervalDomainLift (u t) x ^ r * intervalDomainLift (v t) x *
      (1 + intervalDomainLift (v t) x) ^ (-p.β)
  let Bell : ℝ := ∫ x in (0 : ℝ)..1,
    intervalDomainLift (u t) x ^ (r + p.γ) *
      (1 + intervalDomainLift (v t) x) ^ (-p.β)
  have ht : t ∈ Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hA0 : 0 ≤ Aell := by
    dsimp [Aell]
    exact intervalIntegral.integral_nonneg (by norm_num) (fun x hx =>
      mul_nonneg (mul_nonneg
        (Real.rpow_nonneg (solution_lift_pos_Icc hsol ht x hx).le _)
        (lift_v_nonneg_Icc hsol ht0 htT x hx))
        (Real.rpow_nonneg (by
          linarith [lift_v_nonneg_Icc hsol ht0 htT x hx]) _))
  have hBell0 : 0 ≤ Bell := by
    dsimp [Bell]
    exact intervalIntegral.integral_nonneg (by norm_num) (fun x hx =>
      mul_nonneg
        (Real.rpow_nonneg (solution_lift_pos_Icc hsol ht x hx).le _)
        (Real.rpow_nonneg (by
          linarith [lift_v_nonneg_Icc hsol ht0 htT x hx]) _))
  have hid := elliptic_multiplier_ibp_identity_eta
    (p := p) (T := T) (t := t) (r := r) (eta := p.β)
      (u := u) (v := v) hsol ht0 htT
  change p.β * J = r * S + p.μ * Aell - p.ν * Bell at hid
  have hraw : r * S ≤ p.β * J + p.ν * Bell := by
    have hmuA : 0 ≤ p.μ * Aell := mul_nonneg p.hμ.le hA0
    nlinarith
  have hkcancel : k * r = p.χ₀ * (P - 1) := by
    dsimp [k]
    field_simp [hr.ne']
  have hSeq := lpSignedCrossIntegralM_eq_descentSignedMixed
    (P := P) hsol ht0 htT
  have hcross0 :
      p.χ₀ * (P - 1) * lpSignedCrossIntegralM p P u v t ≤
        k * (p.β * J + p.ν * Bell) := by
    rw [hSeq]
    change p.χ₀ * (P - 1) * S ≤ k * (p.β * J + p.ν * Bell)
    rw [← hkcancel]
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hraw hk
  have hJeq : J = ∫ x in (0 : ℝ)..1,
      intervalDomainLift (u t) x ^ r *
        (|deriv (intervalDomainLift (v t)) x| ^ 2 /
          (1 + intervalDomainLift (v t) x) ^ (1 + p.β)) := by
    simpa [J, add_comm] using descentVGradient_eq_div
      (r := r) (eta := p.β + 1) hsol ht0 htT
  have hJ := critical_weighted_gradient_moment_le_paperMstar
    (r := r) (s := s) (beta := p.β) hsol ht0 htT hbeta hr hrs
  dsimp only at hJ
  rw [← hJeq] at hJ
  have hroot : intervalPaperMstar p q ^ (1 / q) =
      theorem13CriticalProfile p P := by
    unfold theorem13CriticalProfile
    rw [show (P + p.α) / p.γ = q by rfl]
    congr 1
    dsimp [q, s]
    field_simp [p.hγ.ne', (add_pos hP0 p.hα).ne']
  rw [hroot] at hJ
  have hBdrop : Bell ≤ Z := by
    have hb := weighted_u_power_le_unweighted
      (r := r + p.γ) hsol ht0 htT hbeta
    simpa [Bell, Z, hrs] using hb
  have hPsi : p.β * Theta_beta p.β = Psi_beta p.β := by
    by_cases hb0 : p.β = 0
    · rw [hb0]
      simp [Psi_beta_zero]
    · exact (Psi_beta_eq_beta_mul_Theta_beta
        (lt_of_le_of_ne hbeta (Ne.symm hb0))).symm
  have hinner : p.β * J + p.ν * Bell ≤
      (p.ν + Psi_beta p.β * theorem13CriticalProfile p P) * Z := by
    have hJmul := mul_le_mul_of_nonneg_left hJ hbeta
    have hBmul := mul_le_mul_of_nonneg_left hBdrop p.hν.le
    have hJmul' : p.β * J ≤
        (Psi_beta p.β * theorem13CriticalProfile p P) * Z := by
      calc
        _ ≤ p.β * (Theta_beta p.β * theorem13CriticalProfile p P * Z) := hJmul
        _ = (Psi_beta p.β * theorem13CriticalProfile p P) * Z := by
          rw [← hPsi]
          ring
    nlinarith
  have hcross : p.χ₀ * (P - 1) * lpSignedCrossIntegralM p P u v t ≤
      criticalCaseIIICoefficient p P * Z := by
    calc
      _ ≤ k * (p.β * J + p.ν * Bell) := hcross0
      _ ≤ k * ((p.ν + Psi_beta p.β * theorem13CriticalProfile p P) * Z) :=
        mul_le_mul_of_nonneg_left hinner hk
      _ = criticalCaseIIICoefficient p P * Z := by
        dsimp [k, criticalCaseIIICoefficient, r]
        ring
  have hZdomain : Z = intervalDomain.integral
      (fun x => (u t x) ^ (P + p.α)) := by
    dsimp [Z, s]
    exact (intervalDomain_integral_power_lift
      (a := P + p.α) (f := u t)).symm
  rwa [hZdomain] at hcross
