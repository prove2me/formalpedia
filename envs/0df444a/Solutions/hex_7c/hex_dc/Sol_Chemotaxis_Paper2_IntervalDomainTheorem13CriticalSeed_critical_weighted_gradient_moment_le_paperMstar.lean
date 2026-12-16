-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainTheorem13CriticalSeed.critical_weighted_gradient_moment_le_paperMstar
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:38:35.571876+00:00
-- url     : https://prove2.me/submissions/c737adee-9f74-4f57-8ea0-9d63d3186e11

import Definitions.hex_43.hex_08.Def_Chemotaxis_Paper2_IntervalDomainMFlux
import Definitions.hex_a3.hex_bf.Def_Chemotaxis_Paper2_IntervalDomainMMass
import Definitions.hex_ad.hex_c5.Def_Chemotaxis_Paper2_IntervalDomainTheorem13CriticalConstants
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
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
import Mathlib.Analysis.InnerProductSpace.NormPow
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
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Theorems.hex_4e.hex_82.Thm_Chemotaxis_Paper2_IntervalDomainPaperWeightedGradientMstar_intervalLogGradientEstimate_lift

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Filter Topology
namespace Chemotaxis.Paper2
noncomputable section
lemma Theta_beta_pos {beta : ℝ} (hbeta : 0 < beta) :
    0 < Theta_beta beta := by
  unfold Theta_beta
  positivity
lemma Theta_beta_zero :
    Theta_beta 0 = 1 := by
  norm_num [Theta_beta]
lemma Theta_beta_pos_of_nonneg {beta : ℝ} (hbeta : 0 ≤ beta) :
    0 < Theta_beta beta := by
  by_cases hzero : beta = 0
  · subst beta
    rw [Theta_beta_zero]
    norm_num
  · exact Theta_beta_pos (lt_of_le_of_ne hbeta (Ne.symm hzero))
end
end Chemotaxis.Paper2
end

section
open MeasureTheory
open scoped Topology
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalFullKernelRegularity
/-- Continuity of `deriv (lift f)` on the closed `[0,1]` from closed-`C²` and the
genuine endpoint Neumann values `derivWithin (lift f) [0,1] {0,1} = 0`. -/
theorem deriv_intervalDomainLift_continuousOn_Icc_of_regularity
    {f : intervalDomainPoint → ℝ}
    (hf : ContDiffOn ℝ 2 (intervalDomainLift f) (Set.Icc (0 : ℝ) 1))
    (hdw0 : derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) 0 = 0)
    (hdw1 : derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) 1 = 0) :
    ContinuousOn (deriv (intervalDomainLift f)) (Set.Icc (0:ℝ) 1) := by
  refine (continuousOn_derivWithin_of_contDiffOn_two hf).congr ?_
  intro x hx
  rcases eq_or_lt_of_le hx.1 with hx0 | hx0
  · rw [← hx0, deriv_intervalDomainLift_eq_zero_at_zero, hdw0]
  · rcases eq_or_lt_of_le hx.2 with hx1 | hx1
    · rw [hx1, deriv_intervalDomainLift_eq_zero_at_one, hdw1]
    · exact deriv_eq_derivWithin_interior ⟨hx0, hx1⟩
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
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
noncomputable section
namespace Chemotaxis.Paper2
theorem intervalDomain_weighted_v_integral_lift
    {f : intervalDomain.Point → ℝ} {q : ℝ} :
    intervalDomain.integral
        (fun x => (intervalDomain.gradNorm f x) ^ (2 * q) / f x ^ q) =
      ∫ y in (0 : ℝ)..1,
        |deriv (intervalDomainLift f) y| ^ (2 * q) /
          intervalDomainLift f y ^ q := by
  change intervalDomainIntegral
      (fun x => (intervalDomainGradNorm f x) ^ (2 * q) / f x ^ q) = _
  rw [intervalDomainIntegral]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hy
  simp [intervalDomainLift, intervalDomainGradNorm, hy]
theorem intervalDomain_weighted_one_add_v_integral_lift
    {f : intervalDomain.Point → ℝ} {q beta : ℝ} :
    intervalDomain.integral
        (fun x => (intervalDomain.gradNorm f x) ^ (2 * q) /
          (1 + f x) ^ ((1 + beta) * q)) =
      ∫ y in (0 : ℝ)..1,
        |deriv (intervalDomainLift f) y| ^ (2 * q) /
          (1 + intervalDomainLift f y) ^ ((1 + beta) * q) := by
  change intervalDomainIntegral
      (fun x => (intervalDomainGradNorm f x) ^ (2 * q) /
        (1 + f x) ^ ((1 + beta) * q)) = _
  rw [intervalDomainIntegral]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hy
  simp [intervalDomainLift, intervalDomainGradNorm, hy]
theorem intervalDomain_power_integral_lift_prime
    {f : intervalDomain.Point → ℝ} {q : ℝ} :
    intervalDomain.integral (fun x => f x ^ q) =
      ∫ y in (0 : ℝ)..1, intervalDomainLift f y ^ q := by
  change intervalDomainIntegral (fun x => f x ^ q) = _
  rw [intervalDomainIntegral]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hy
  simp [intervalDomainLift, hy]
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
theorem deriv_v_continuousOn_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ContinuousOn (deriv (intervalDomainLift (v t))) (Set.Icc (0 : ℝ) 1) := by
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hV := (hsol.regularity.2.2.2.2.1 t ht).2
  have hdw0 : derivWithin (intervalDomainLift (v t)) (Set.Icc (0 : ℝ) 1) 0 = 0 := by
    let X0 : intervalDomain.Point := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    have hbd : X0 ∈ intervalDomainM.boundary := Or.inl rfl
    have hN := (hsol.neumann ht.1 ht.2 hbd).2
    have hnormal : derivWithin (intervalDomainLift (v t)) (Set.Ici (0 : ℝ)) 0 = 0 := by
      simpa [intervalDomainM, intervalDomainNormalDeriv, X0] using hN
    have hsets : (Set.Icc (0 : ℝ) 1 : Set ℝ) =ᶠ[𝓝 (0 : ℝ)] Set.Ici 0 := by
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with y hy
      apply propext
      constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, le_of_lt hy⟩
    rwa [derivWithin_congr_set hsets]
  have hdw1 : derivWithin (intervalDomainLift (v t)) (Set.Icc (0 : ℝ) 1) 1 = 0 := by
    let X1 : intervalDomain.Point := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
    have hbd : X1 ∈ intervalDomainM.boundary := Or.inr rfl
    have hN := (hsol.neumann ht.1 ht.2 hbd).2
    have hnormal : derivWithin (intervalDomainLift (v t)) (Set.Iic (1 : ℝ)) 1 = 0 := by
      simpa [intervalDomainM, intervalDomainNormalDeriv, X1] using hN
    have hsets : (Set.Icc (0 : ℝ) 1 : Set ℝ) =ᶠ[𝓝 (1 : ℝ)] Set.Iic 1 := by
      filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with y hy
      apply propext
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨le_of_lt hy, h⟩
    rwa [derivWithin_congr_set hsets]
  exact deriv_intervalDomainLift_continuousOn_Icc_of_regularity
    hV.1 hdw0 hdw1
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainPaperWeightedGradientMstar
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainTheorem13CriticalConstants
lemma intervalLogGradientMstar_eq
    (p : CM2Params) {q : ℝ} (hq : 1 < q) :
    intervalLogGradientMstar p q =
      p.ν ^ q * ((2 / q) * (2 * (q - 1) / q) ^ (q - 1)) := by
  let pH : ℝ := q / (q - 1)
  let scale : ℝ := ((p.μ / 2) * pH) ^ (1 / pH)
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqm1 : 0 < q - 1 := sub_pos.mpr hq
  have hpH : 0 < pH := by dsimp [pH]; positivity
  have hscale : 0 < scale := by
    dsimp [scale]
    exact Real.rpow_pos_of_pos
      (mul_pos (div_pos p.hμ (by norm_num)) hpH) _
  have hscaleq :
      scale ^ q =
        p.μ ^ (q - 1) * (q / (2 * (q - 1))) ^ (q - 1) := by
    have hbase : (p.μ / 2) * pH = p.μ * (q / (2 * (q - 1))) := by
      dsimp [pH]
      field_simp [hqm1.ne']
    have hexp : 1 / pH = (q - 1) / q := by
      dsimp [pH]
      field_simp [hq0.ne', hqm1.ne']
    dsimp [scale]
    have hratio0 : 0 ≤ q / (2 * (q - 1)) := by positivity
    rw [hbase, hexp, ← Real.rpow_mul (mul_nonneg p.hμ.le hratio0)]
    have he : (q - 1) / q * q = q - 1 := by field_simp [hq0.ne']
    rw [he, Real.mul_rpow p.hμ.le (by positivity : 0 ≤ q / (2 * (q - 1)))]
  have hmupow : p.μ ^ q = p.μ ^ (q - 1) * p.μ := by
    calc
      p.μ ^ q = p.μ ^ ((q - 1) + 1) := by congr 1; ring
      _ = p.μ ^ (q - 1) * p.μ ^ (1 : ℝ) := Real.rpow_add p.hμ _ _
      _ = p.μ ^ (q - 1) * p.μ := by rw [Real.rpow_one]
  have hratioInv :
      ((q / (2 * (q - 1))) ^ (q - 1))⁻¹ =
        (2 * (q - 1) / q) ^ (q - 1) := by
    have hratio0 : 0 ≤ q / (2 * (q - 1)) := by positivity
    rw [← Real.inv_rpow hratio0]
    congr 2
    field_simp [hq0.ne', hqm1.ne']
  have hmupowpos : 0 < p.μ ^ (q - 1) := Real.rpow_pos_of_pos p.hμ _
  have hratioPos : 0 < (q / (2 * (q - 1))) ^ (q - 1) :=
    Real.rpow_pos_of_pos (by positivity) _
  unfold intervalLogGradientMstar paperEllipticSourceYoungConstant
  dsimp [pH, scale]
  change p.μ ^ q *
      (2 * ((p.ν / scale) ^ q / q) / p.μ) = _
  rw [Real.div_rpow p.hν.le hscale.le, hscaleq, hmupow]
  rw [show p.ν ^ q /
        (p.μ ^ (q - 1) * (q / (2 * (q - 1))) ^ (q - 1)) =
      p.ν ^ q *
        (p.μ ^ (q - 1) * (q / (2 * (q - 1))) ^ (q - 1))⁻¹ by
      rw [div_eq_mul_inv],
    show (p.μ ^ (q - 1) * (q / (2 * (q - 1))) ^ (q - 1))⁻¹ =
        (p.μ ^ (q - 1))⁻¹ *
          ((q / (2 * (q - 1))) ^ (q - 1))⁻¹ by rw [mul_inv],
    hratioInv]
  simp only [div_eq_mul_inv]
  field_simp [p.hμ.ne', hq0.ne', hmupowpos.ne', hratioPos.ne']
lemma intervalLogGradientMstar_le_paperMstar
    (p : CM2Params) {q : ℝ} (hq : 1 < q) :
    intervalLogGradientMstar p q ≤ intervalPaperMstar p q := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqm1 : 0 ≤ q - 1 := (sub_pos.mpr hq).le
  let r : ℝ := 2 * (q - 1) / q
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr2 : r ≤ 2 := by
    dsimp [r]
    apply (div_le_iff₀ hq0).2
    nlinarith
  have hrpow : r ^ (q - 1) ≤ (2 : ℝ) ^ (q - 1) :=
    Real.rpow_le_rpow hr0 hr2 hqm1
  have hcoef :
      (2 / q) * r ^ (q - 1) ≤ (2 : ℝ) ^ q / q := by
    have hfac : 0 ≤ 2 / q := by positivity
    calc
      (2 / q) * r ^ (q - 1) ≤
          (2 / q) * (2 : ℝ) ^ (q - 1) :=
        mul_le_mul_of_nonneg_left hrpow hfac
      _ = (2 : ℝ) ^ q / q := by
        have hpow : (2 : ℝ) ^ q = (2 : ℝ) ^ (q - 1) * 2 := by
          calc
            (2 : ℝ) ^ q = (2 : ℝ) ^ ((q - 1) + 1) := by congr 1; ring
            _ = (2 : ℝ) ^ (q - 1) * (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_add (by norm_num) _ _
            _ = (2 : ℝ) ^ (q - 1) * 2 := by rw [Real.rpow_one]
        rw [hpow]
        ring
  have h8 : 1 ≤ (8 : ℝ) ^ q :=
    Real.one_le_rpow (by norm_num) hq0.le
  have h2q0 : 0 ≤ (2 : ℝ) ^ q := Real.rpow_nonneg (by norm_num) _
  have hmuq0 : 0 ≤ p.μ ^ q := Real.rpow_nonneg p.hμ.le _
  have hmupos : 0 < p.μ ^ q := Real.rpow_pos_of_pos p.hμ _
  have hfirst :
      (2 : ℝ) ^ q / q ≤
        ((8 : ℝ) ^ q / q) *
          ((2 : ℝ) ^ q + 1 / p.μ ^ q) := by
    have ha : 1 / q ≤ (8 : ℝ) ^ q / q :=
      div_le_div_of_nonneg_right h8 hq0.le
    have hb : (2 : ℝ) ^ q ≤ (2 : ℝ) ^ q + 1 / p.μ ^ q := by
      exact le_add_of_nonneg_right (one_div_nonneg.mpr hmuq0)
    have hmul := mul_le_mul ha hb h2q0 (by positivity : 0 ≤ (8 : ℝ) ^ q / q)
    calc
      (2 : ℝ) ^ q / q = (1 / q) * (2 : ℝ) ^ q := by ring
      _ ≤ ((8 : ℝ) ^ q / q) *
          ((2 : ℝ) ^ q + 1 / p.μ ^ q) := hmul
  have hsecond :
      0 ≤ (2 : ℝ) ^ (2 * q) / ((q - 1) * q ^ q) := by
    positivity
  have hbracket :
      (2 : ℝ) ^ q / q ≤
        ((8 : ℝ) ^ q / q) * intervalHessianOptimalConstant q *
            ((2 : ℝ) ^ q + 1 / p.μ ^ q) +
          (2 : ℝ) ^ (2 * q) / ((q - 1) * q ^ q) := by
    rw [intervalHessianOptimalConstant_eq_one, mul_one]
    exact hfirst.trans (le_add_of_nonneg_right hsecond)
  rw [intervalLogGradientMstar_eq p hq]
  unfold intervalPaperMstar
  exact mul_le_mul_of_nonneg_left (hcoef.trans hbracket)
    (Real.rpow_nonneg p.hν.le q)
lemma intervalDomainM_weighted_v_integral_lift
    {f : intervalDomainPoint → ℝ} {q : ℝ} :
    intervalDomainM.integral
        (fun x => intervalDomainM.gradNorm f x ^ (2 * q) / f x ^ q) =
      ∫ y in (0 : ℝ)..1,
        |deriv (intervalDomainLift f) y| ^ (2 * q) /
          intervalDomainLift f y ^ q := by
  simpa [intervalDomainM, intervalDomain] using
    (intervalDomain_weighted_v_integral_lift (f := f) (q := q))
lemma intervalDomainM_weighted_one_add_v_integral_lift
    {f : intervalDomainPoint → ℝ} {q beta : ℝ} :
    intervalDomainM.integral
        (fun x => intervalDomainM.gradNorm f x ^ (2 * q) /
          (1 + f x) ^ ((1 + beta) * q)) =
      ∫ y in (0 : ℝ)..1,
        |deriv (intervalDomainLift f) y| ^ (2 * q) /
          (1 + intervalDomainLift f y) ^ ((1 + beta) * q) := by
  simpa [intervalDomainM, intervalDomain] using
    (intervalDomain_weighted_one_add_v_integral_lift
      (f := f) (q := q) (beta := beta))
lemma intervalDomainM_power_integral_lift
    {f : intervalDomainPoint → ℝ} {q : ℝ} :
    intervalDomainM.integral (fun x => f x ^ q) =
      ∫ y in (0 : ℝ)..1, intervalDomainLift f y ^ q := by
  simpa [intervalDomainM, intervalDomain] using
    (intervalDomain_power_integral_lift_prime (f := f) (q := q))
/-- Paper 2, Proposition 2.2 on the faithful general-`m` interval model,
with the literal coefficient `M*` from (1.18). -/
theorem intervalDomainM_weightedGradientEstimate_paperMstar
    {p : CM2Params} {T q beta : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hq : 1 < q) (hbeta : 0 ≤ beta) :
    WeightedGradientEstimate intervalDomainM q beta p.γ
      (intervalPaperMstar p q) T u v := by
  intro t ht0 htT
  have hsmall := intervalLogGradientEstimate_lift hsol hq hbeta t ht0 htT
  have hM := intervalLogGradientMstar_le_paperMstar p hq
  have hU0 : 0 ≤ ∫ x in (0 : ℝ)..1,
      intervalDomainLift (u t) x ^ (p.γ * q) := by
    exact intervalIntegral.integral_nonneg (by norm_num) (fun x hx =>
      Real.rpow_nonneg
        (solution_lift_pos_Icc hsol ⟨ht0, htT⟩ x hx).le _)
  constructor
  · have hscale := mul_le_mul_of_nonneg_right hM hU0
    rw [intervalDomainM_weighted_v_integral_lift,
      intervalDomainM_power_integral_lift]
    exact hsmall.1.trans hscale
  · have htheta0 : 0 ≤ Theta_beta beta ^ q :=
      Real.rpow_nonneg (Theta_beta_pos_of_nonneg hbeta).le _
    have hscale :
        Theta_beta beta ^ q * intervalLogGradientMstar p q *
            (∫ x in (0 : ℝ)..1,
              intervalDomainLift (u t) x ^ (p.γ * q)) ≤
          Theta_beta beta ^ q * intervalPaperMstar p q *
            (∫ x in (0 : ℝ)..1,
              intervalDomainLift (u t) x ^ (p.γ * q)) := by
      calc
        _ = Theta_beta beta ^ q *
            (intervalLogGradientMstar p q *
              (∫ x in (0 : ℝ)..1,
                intervalDomainLift (u t) x ^ (p.γ * q))) := by ring
        _ ≤ Theta_beta beta ^ q *
            (intervalPaperMstar p q *
              (∫ x in (0 : ℝ)..1,
                intervalDomainLift (u t) x ^ (p.γ * q))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hM hU0) htheta0
        _ = _ := by ring
    rw [intervalDomainM_weighted_one_add_v_integral_lift,
      intervalDomainM_power_integral_lift]
    exact hsmall.2.trans hscale
end Chemotaxis.Paper2.IntervalDomainPaperWeightedGradientMstar
end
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
/-- Algebra identifying the conjugate power of the weighted gradient
factor with the exact integrand in Proposition 2.2. -/
theorem weighted_gradient_factor_rpow
    {q beta Vx V : ℝ} (hq : 0 ≤ q) (hV : 0 ≤ V) :
    (|Vx| ^ 2 / (1 + V) ^ (1 + beta)) ^ q =
      |Vx| ^ (2 * q) / (1 + V) ^ ((1 + beta) * q) := by
  have _ := hq
  have hbase : 0 ≤ 1 + V := by linarith
  rw [Real.div_rpow (sq_nonneg _) (Real.rpow_nonneg hbase _),
    ← Real.rpow_mul hbase]
  have habs : 0 ≤ |Vx| := abs_nonneg _
  rw [show |Vx| ^ (2 : ℕ) = |Vx| ^ (2 : ℝ) by
      simp,
    ← Real.rpow_mul habs]
end Chemotaxis.Paper2.IntervalDomainTheorem13StrongLogisticConstruction
end
end

section
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainTheorem13CriticalSeed
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.Paper2.IntervalDomainTheorem13CriticalConstants
open Chemotaxis.Paper2.IntervalDomainPaperWeightedGradientMstar
open Chemotaxis.Paper2.IntervalDomainTheorem13StrongLogisticConstruction
/-- Hölder on the unit interval, stated for nonnegative continuous functions
so every `MemLp` premise is discharged internally. -/
theorem unitInterval_integral_mul_le_holder
    {F G : ℝ → ℝ} {pH qH : ℝ}
    (hconj : pH.HolderConjugate qH)
    (hFcont : ContinuousOn F (Set.Icc (0 : ℝ) 1))
    (hGcont : ContinuousOn G (Set.Icc (0 : ℝ) 1))
    (hF0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ F x)
    (hG0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ G x) :
    (∫ x in (0 : ℝ)..1, F x * G x) ≤
      (∫ x in (0 : ℝ)..1, F x ^ pH) ^ (1 / pH) *
        (∫ x in (0 : ℝ)..1, G x ^ qH) ^ (1 / qH) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hFmeas : AEStronglyMeasurable F μ := by
    dsimp [μ]
    exact hFcont.aestronglyMeasurable_of_subset_isCompact isCompact_Icc
      measurableSet_Ioc (fun x hx => ⟨le_of_lt hx.1, hx.2⟩)
  have hGmeas : AEStronglyMeasurable G μ := by
    dsimp [μ]
    exact hGcont.aestronglyMeasurable_of_subset_isCompact isCompact_Icc
      measurableSet_Ioc (fun x hx => ⟨le_of_lt hx.1, hx.2⟩)
  obtain ⟨CF, hCF⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn hFcont
  obtain ⟨CG, hCG⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn hGcont
  have hFbound : ∀ᵐ x ∂μ, ‖F x‖ ≤ CF := by
    dsimp [μ]
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun x hx => hCF x ⟨le_of_lt hx.1, hx.2⟩
  have hGbound : ∀ᵐ x ∂μ, ‖G x‖ ≤ CG := by
    dsimp [μ]
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun x hx => hCG x ⟨le_of_lt hx.1, hx.2⟩
  have hFmem : MemLp F (ENNReal.ofReal pH) μ :=
    MemLp.of_bound hFmeas CF hFbound
  have hGmem : MemLp G (ENNReal.ofReal qH) μ :=
    MemLp.of_bound hGmeas CG hGbound
  have hFae : 0 ≤ᵐ[μ] F := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    exact hF0 x ⟨le_of_lt hx.1, hx.2⟩
  have hGae : 0 ≤ᵐ[μ] G := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    exact hG0 x ⟨le_of_lt hx.1, hx.2⟩
  have hh := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := μ) hconj hFae hGae hFmem hGmem
  have hleft : (∫ x in (0 : ℝ)..1, F x * G x) = ∫ x, F x * G x ∂μ := by
    simp [μ, intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  have hFp : (∫ x in (0 : ℝ)..1, F x ^ pH) = ∫ x, F x ^ pH ∂μ := by
    simp [μ, intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  have hGq : (∫ x in (0 : ℝ)..1, G x ^ qH) = ∫ x, G x ^ qH ∂μ := by
    simp [μ, intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  rwa [hleft, hFp, hGq]
end Chemotaxis.Paper2.IntervalDomainTheorem13CriticalSeed
end
end

open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainTheorem13CriticalSeed
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.Paper2.IntervalDomainTheorem13CriticalConstants
open Chemotaxis.Paper2.IntervalDomainPaperWeightedGradientMstar
open Chemotaxis.Paper2.IntervalDomainTheorem13StrongLogisticConstruction

theorem solution
    {p : CM2Params} {T t r s beta : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hbeta : 0 ≤ beta) (hr : 0 < r) (hrs : s = r + p.γ) :
    let q : ℝ := s / p.γ
    (∫ x in (0 : ℝ)..1,
        intervalDomainLift (u t) x ^ r *
          (|deriv (intervalDomainLift (v t)) x| ^ 2 /
            (1 + intervalDomainLift (v t) x) ^ (1 + beta))) ≤
      Theta_beta beta * intervalPaperMstar p q ^ (1 / q) *
        (∫ x in (0 : ℝ)..1, intervalDomainLift (u t) x ^ s) := by
  dsimp only
  let q : ℝ := s / p.γ
  let pH : ℝ := s / r
  let U : ℝ → ℝ := intervalDomainLift (u t)
  let V : ℝ → ℝ := intervalDomainLift (v t)
  let W : ℝ → ℝ := fun x =>
    |deriv V x| ^ 2 / (1 + V x) ^ (1 + beta)
  have hs : 0 < s := by rw [hrs]; exact add_pos hr p.hγ
  have hq : 1 < q := by
    dsimp [q]
    rw [one_lt_div p.hγ]
    rw [hrs]
    linarith
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hpH : 1 < pH := by
    dsimp [pH]
    rw [one_lt_div hr]
    rw [hrs]
    linarith [p.hγ]
  have hpH0 : 0 < pH := zero_lt_one.trans hpH
  have hconj : pH.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hpH, ?_⟩
    dsimp [pH, q]
    rw [hrs]
    field_simp [hr.ne', p.hγ.ne', (add_pos hr p.hγ).ne']
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hUpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < U x := by
    simpa [U] using solution_lift_pos_Icc hsol ht
  have hV0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ V x := by
    simpa [V] using lift_v_nonneg_Icc hsol ht0 htT
  have hUcont : ContinuousOn U (Set.Icc (0 : ℝ) 1) := by
    simpa [U] using solution_lift_continuousOn_Icc hsol ht
  have hVcont : ContinuousOn V (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn
  have hdVcont : ContinuousOn (deriv V) (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using deriv_v_continuousOn_Icc hsol ht0 htT
  have hW0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ W x := by
    intro x hx
    dsimp [W]
    exact div_nonneg (sq_nonneg _)
      (Real.rpow_nonneg (by linarith [hV0 x hx]) _)
  have hWcont : ContinuousOn W (Set.Icc (0 : ℝ) 1) := by
    dsimp [W]
    exact (hdVcont.abs.pow 2).div
      ((continuousOn_const.add hVcont).rpow_const (fun x hx => Or.inl
        (ne_of_gt (show 0 < 1 + V x by linarith [hV0 x hx]))))
      (fun x hx => ne_of_gt
        (Real.rpow_pos_of_pos (by linarith [hV0 x hx]) _))
  have hFcont : ContinuousOn (fun x => U x ^ r) (Set.Icc (0 : ℝ) 1) :=
    hUcont.rpow_const (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))
  have hholder := unitInterval_integral_mul_le_holder hconj hFcont hWcont
    (fun x hx => Real.rpow_nonneg (hUpos x hx).le _)
    hW0
  have hUpow : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (U x ^ r) ^ pH = U x ^ s := by
    intro x hx
    rw [← Real.rpow_mul (hUpos x hx).le]
    dsimp [pH]
    have he : r * (s / r) = s := by field_simp [hr.ne']
    rw [he]
  have hWpow : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      W x ^ q = |deriv V x| ^ (2 * q) /
        (1 + V x) ^ ((1 + beta) * q) := by
    intro x hx
    exact weighted_gradient_factor_rpow hq0.le (hV0 x hx)
  have hholder' :
      (∫ x in (0 : ℝ)..1, U x ^ r * W x) ≤
        (∫ x in (0 : ℝ)..1, U x ^ s) ^ (1 / pH) *
          (∫ x in (0 : ℝ)..1,
            |deriv V x| ^ (2 * q) /
              (1 + V x) ^ ((1 + beta) * q)) ^ (1 / q) := by
    have hFint : (∫ x in (0 : ℝ)..1, (U x ^ r) ^ pH) =
        ∫ x in (0 : ℝ)..1, U x ^ s := by
      apply intervalIntegral.integral_congr
      intro x hx
      simpa [Set.uIcc_of_le zero_le_one] using
        hUpow x (by simpa [Set.uIcc_of_le zero_le_one] using hx)
    have hWint : (∫ x in (0 : ℝ)..1, W x ^ q) =
        ∫ x in (0 : ℝ)..1,
          |deriv V x| ^ (2 * q) /
            (1 + V x) ^ ((1 + beta) * q) := by
      apply intervalIntegral.integral_congr
      intro x hx
      exact hWpow x (by simpa [Set.uIcc_of_le zero_le_one] using hx)
    rwa [hFint, hWint] at hholder
  have hweighted :=
    (intervalDomainM_weightedGradientEstimate_paperMstar
      (p := p) (T := T) (u := u) (v := v) hsol hq hbeta) t ht0 htT
  have hweightedLift :
      (∫ x in (0 : ℝ)..1,
          |deriv V x| ^ (2 * q) /
            (1 + V x) ^ ((1 + beta) * q)) ≤
        Theta_beta beta ^ q * intervalPaperMstar p q *
          (∫ x in (0 : ℝ)..1, U x ^ s) := by
    rw [← intervalDomainM_weighted_one_add_v_integral_lift,
      ← intervalDomainM_power_integral_lift]
    have he : p.γ * q = s := by
      dsimp [q]
      field_simp [p.hγ.ne']
    simpa [V, U, he] using hweighted.2
  let Z : ℝ := ∫ x in (0 : ℝ)..1, U x ^ s
  let A : ℝ := ∫ x in (0 : ℝ)..1,
    |deriv V x| ^ (2 * q) / (1 + V x) ^ ((1 + beta) * q)
  have hZ0 : 0 ≤ Z := by
    dsimp [Z]
    exact intervalIntegral.integral_nonneg (by norm_num) (fun x hx =>
      Real.rpow_nonneg (hUpos x hx).le _)
  have hA0 : 0 ≤ A := by
    dsimp [A]
    exact intervalIntegral.integral_nonneg (by norm_num) (fun x hx =>
      div_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (by linarith [hV0 x hx]) _))
  have htheta : 0 < Theta_beta beta := Theta_beta_pos_of_nonneg hbeta
  have hM : 0 < intervalPaperMstar p q := intervalPaperMstar_pos p hq
  have hroot := Real.rpow_le_rpow hA0 (by simpa [A, Z] using hweightedLift)
    (one_div_nonneg.mpr hq0.le)
  have hfactor :
      (Theta_beta beta ^ q * intervalPaperMstar p q * Z) ^ (1 / q) =
        Theta_beta beta * intervalPaperMstar p q ^ (1 / q) * Z ^ (1 / q) := by
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg htheta.le _)
          hM.le) hZ0,
      Real.mul_rpow (Real.rpow_nonneg htheta.le _) hM.le]
    have hthetaCancel : (Theta_beta beta ^ q) ^ (1 / q) = Theta_beta beta := by
      rw [← Real.rpow_mul htheta.le]
      have he : q * (1 / q) = 1 := by field_simp [hq0.ne']
      rw [he, Real.rpow_one]
    rw [hthetaCancel]
  have hexp : 1 / pH + 1 / q = 1 := by
    dsimp [pH, q]
    rw [hrs]
    field_simp [hr.ne', p.hγ.ne', (add_pos hr p.hγ).ne']
  have hZfactor : Z ^ (1 / pH) * Z ^ (1 / q) = Z := by
    rw [← Real.rpow_add_of_nonneg hZ0
      (one_div_nonneg.mpr hpH0.le) (one_div_nonneg.mpr hq0.le),
      hexp, Real.rpow_one]
  calc
    (∫ x in (0 : ℝ)..1, U x ^ r * W x) ≤
        Z ^ (1 / pH) * A ^ (1 / q) := by simpa [Z, A] using hholder'
    _ ≤ Z ^ (1 / pH) *
        (Theta_beta beta ^ q * intervalPaperMstar p q * Z) ^ (1 / q) :=
      mul_le_mul_of_nonneg_left hroot (Real.rpow_nonneg hZ0 _)
    _ = Theta_beta beta * intervalPaperMstar p q ^ (1 / q) * Z := by
      rw [hfactor]
      rw [show Z ^ (1 / pH) *
          (Theta_beta beta * intervalPaperMstar p q ^ (1 / q) * Z ^ (1 / q)) =
        (Theta_beta beta * intervalPaperMstar p q ^ (1 / q)) *
          (Z ^ (1 / pH) * Z ^ (1 / q)) by ring,
        hZfactor]
    _ = _ := by rfl
