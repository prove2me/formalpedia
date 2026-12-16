-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomainX2SigmaDistance_restart_exponential_bound_of_small_generalM
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:17:09.18021+00:00
-- url     : https://prove2.me/submissions/31c677d9-c7aa-4f67-adc0-0538048b5999

import Definitions.hex_dd.hex_41.Def_Chemotaxis_PDE_Interval_WeightedCoefficientDuhamel
import Definitions.hex_59.hex_fd.Def_Chemotaxis_PDE_RestartedMildSmoothing
import Definitions.hex_ba.hex_8b.Def_Chemotaxis_Paper2_IntervalDomainMPhysicalRestart
import Definitions.hex_4b.hex_97.Def_Chemotaxis_Paper3_IntervalDomainStrongTimeNormContinuityGeneralM
import Mathlib
import Theorems.hex_a0.hex_6c.Thm_Chemotaxis_Paper3_WeightedQuadraticDuhamelData_exponential_bound
import Theorems.hex_b3.hex_f0.Thm_Chemotaxis_Paper3_exists_fullNonlinearRemainderFluxExpansionData_of_X2Sigma_ball_uniform_generalM
import Theorems.hex_cd.hex_15.Thm_Chemotaxis_Paper3_exists_paper3UxxPhysicalRepGeneralM_continuousOn_strictSlab
import Theorems.hex_a3.hex_d1.Thm_Chemotaxis_Paper3_intervalDomainX2SigmaRealizationBounds_of_continuous
import Theorems.hex_f3.hex_87.Thm_Chemotaxis_Paper3_paper3StrongDuhamelIntegrand_intervalIntegrable_generalM
import Theorems.hex_2b.hex_32.Thm_Chemotaxis_Paper3_weightedPerturbationCoeff_sub_norm_le_of_value_uxx_bounds_generalM

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Chemotaxis.PDE.SectorialOperator
open Chemotaxis.PDE.FractionalPower
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Full-mode positive-time smoothing in total fractional-power energy. -/
theorem unitIntervalLinearized_fractionalPowerEnergy_le_full
    (p : CM2Params) {uStar vStar gap sigma theta t : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearSpectralGap p uStar vStar gap)
    (htheta : 0 < theta) (ht : 0 < t)
    {a : ℕ → ℂ}
    (ha : Summable fun n : ℕ => fractionalPowerEnergyTerm 1 sigma a n) :
    (∑' n : ℕ,
        fractionalPowerEnergyTerm 1 (sigma + theta)
          (diagonalSemigroupCoeff
            (unitIntervalLinearizedGrowth p uStar vStar) t a) n) ≤
      ((theta /
          (Real.exp 1 *
            ((gap /
              (2 *
                (gap +
                  (|p.χ₀ * p.ν * p.γ *
                      uStar ^ (p.m + p.γ - 1) /
                    (1 + vStar) ^ p.β| + 1)))) * t))) ^ theta *
        Real.exp (-(gap / 2) * t)) ^ 2 *
        (∑' n : ℕ, fractionalPowerEnergyTerm 1 sigma a n) := by
  let K : ℝ :=
    ((theta /
        (Real.exp 1 *
          ((gap /
            (2 *
              (gap +
                (|p.χ₀ * p.ν * p.γ *
                    uStar ^ (p.m + p.γ - 1) /
                  (1 + vStar) ^ p.β| + 1)))) * t))) ^ theta *
      Real.exp (-(gap / 2) * t)) ^ 2
  have hK : 0 ≤ K := sq_nonneg _
  have hmajor : Summable fun n : ℕ =>
      K * fractionalPowerEnergyTerm 1 sigma a n := ha.mul_left K
  have hsum : Summable fun n : ℕ =>
      fractionalPowerEnergyTerm 1 (sigma + theta)
        (diagonalSemigroupCoeff
          (unitIntervalLinearizedGrowth p uStar vStar) t a) n := by
    apply Summable.of_nonneg_of_le
      (fun n => fractionalPowerEnergyTerm_nonneg 1 (sigma + theta) _ n)
      (fun n => ?_) hmajor
    simpa [K] using
      unitIntervalLinearized_fractionalPowerEnergyTerm_le_full
        p heq hgap htheta ht (a := a) n
  have hle := hsum.tsum_le_tsum
    (fun n => by
      simpa [K] using
        unitIntervalLinearized_fractionalPowerEnergyTerm_le_full
          p heq hgap htheta ht (a := a) n)
    hmajor
  simpa [K, ha.tsum_mul_left] using hle
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Full-mode same-order exponential decay in fractional-power energy. -/
theorem unitIntervalLinearized_fractionalPowerEnergy_le_exp
    (p : CM2Params) {uStar vStar gap sigma t : ℝ}
    (hgap : UnitIntervalLinearSpectralGap p uStar vStar gap)
    (ht : 0 ≤ t) {a : ℕ → ℂ}
    (ha : Summable fun n : ℕ => fractionalPowerEnergyTerm 1 sigma a n) :
    (∑' n : ℕ,
        fractionalPowerEnergyTerm 1 sigma
          (diagonalSemigroupCoeff
            (unitIntervalLinearizedGrowth p uStar vStar) t a) n) ≤
      Real.exp (-gap * t) ^ 2 *
        (∑' n : ℕ, fractionalPowerEnergyTerm 1 sigma a n) := by
  have hpoint : ∀ n : ℕ,
      fractionalPowerEnergyTerm 1 sigma
          (diagonalSemigroupCoeff
            (unitIntervalLinearizedGrowth p uStar vStar) t a) n ≤
        Real.exp (-gap * t) ^ 2 *
          fractionalPowerEnergyTerm 1 sigma a n := by
    intro n
    have hg := hgap.2 n
    have hexp :
        Real.exp (t * unitIntervalLinearizedGrowth p uStar vStar n) ≤
          Real.exp (-gap * t) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hleft : 0 ≤
        (1 + unitIntervalNeumannSpectrum.eigenvalue n) ^ (0 : ℝ) *
          Real.exp (t * unitIntervalLinearizedGrowth p uStar vStar n) := by
      positivity
    have hmode :
        (1 + unitIntervalNeumannSpectrum.eigenvalue n) ^ (0 : ℝ) *
          Real.exp (t * unitIntervalLinearizedGrowth p uStar vStar n) ≤
            Real.exp (-gap * t) := by simpa using hexp
    simpa using
      unitIntervalLinearized_fractionalPowerEnergyTerm_le_of_mode
        p (sigma := sigma) (theta := 0) (t := t)
          (K := Real.exp (-gap * t)) n hmode hleft
  have hmajor : Summable fun n : ℕ =>
      Real.exp (-gap * t) ^ 2 * fractionalPowerEnergyTerm 1 sigma a n :=
    ha.mul_left _
  have hsum : Summable fun n : ℕ =>
      fractionalPowerEnergyTerm 1 sigma
        (diagonalSemigroupCoeff
          (unitIntervalLinearizedGrowth p uStar vStar) t a) n :=
    Summable.of_nonneg_of_le
      (fun n => fractionalPowerEnergyTerm_nonneg 1 sigma _ n)
      hpoint hmajor
  exact hsum.tsum_le_tsum hpoint hmajor |>.trans_eq (ha.tsum_mul_left _)
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Chemotaxis.PDE.SectorialOperator
open Chemotaxis.PDE.FractionalPower
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Full-mode `L² -> X_2^sigma` smoothing in norm form.  In particular the
zero mode is propagated by the logistic multiplier; no projection occurs. -/
theorem unitIntervalLinearized_fractionalPowerNorm_le_full
    (p : CM2Params) {uStar vStar gap sigma t : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearSpectralGap p uStar vStar gap)
    (hsigma : 0 < sigma) (ht : 0 < t)
    {a : ℕ → ℂ} (ha : Summable fun n : ℕ => ‖a n‖ ^ 2) :
    Real.sqrt (∑' n : ℕ,
        fractionalPowerEnergyTerm 1 sigma
          (diagonalSemigroupCoeff
            (unitIntervalLinearizedGrowth p uStar vStar) t a) n) ≤
      unitIntervalLinearizedStrongSmoothingConstant
          p uStar vStar gap sigma * t ^ (-sigma) *
        Real.exp (-(gap / 2) * t) * _root_.Chemotaxis.PDE.SectorialOperator.coeffL2Norm a := by
  have ha0 : Summable fun n : ℕ => fractionalPowerEnergyTerm 1 0 a n := by
    simpa [fractionalPowerEnergyTerm, fractionalPowerWeight] using ha
  have henergy := unitIntervalLinearized_fractionalPowerEnergy_le_full
    p heq hgap hsigma ht ha0
  rw [unitInterval_fractionalPowerEnergy_zero_eq_coeffL2Energy] at henergy
  let K := unitIntervalLinearizedStrongSmoothingConstant
      p uStar vStar gap sigma * t ^ (-sigma) *
        Real.exp (-(gap / 2) * t)
  have hK : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg
      (mul_nonneg
        (unitIntervalLinearizedStrongSmoothingConstant_pos
          p hgap.1 hsigma).le
        (Real.rpow_nonneg ht.le _))
      (Real.exp_nonneg _)
  have hfactor :
      (sigma /
          (Real.exp 1 *
            ((gap /
              (2 *
                (gap +
                  (|p.χ₀ * p.ν * p.γ *
                      uStar ^ (p.m + p.γ - 1) /
                    (1 + vStar) ^ p.β| + 1)))) * t))) ^ sigma *
          Real.exp (-(gap / 2) * t) = K := by
    rw [unitIntervalLinearized_smoothing_factor_eq p hgap.1 hsigma ht]
  rw [hfactor] at henergy
  have hroot := Real.sqrt_le_sqrt henergy
  have hbase : 0 ≤ _root_.Chemotaxis.PDE.SectorialOperator.coeffL2Energy a := coeffL2Energy_nonneg a
  unfold _root_.Chemotaxis.PDE.SectorialOperator.coeffL2Norm
  calc
    Real.sqrt (∑' n : ℕ,
        fractionalPowerEnergyTerm 1 sigma
          (diagonalSemigroupCoeff
            (unitIntervalLinearizedGrowth p uStar vStar) t a) n) ≤
        Real.sqrt (K ^ 2 * _root_.Chemotaxis.PDE.SectorialOperator.coeffL2Energy a) := by simpa using hroot
    _ = K * Real.sqrt (_root_.Chemotaxis.PDE.SectorialOperator.coeffL2Energy a) := by
      rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK]
    _ = _ := rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Same-order full-mode decay in the strong norm. -/
theorem unitIntervalLinearized_fractionalPowerNorm_le_exp
    (p : CM2Params) {uStar vStar gap sigma t : ℝ}
    (hgap : UnitIntervalLinearSpectralGap p uStar vStar gap)
    (ht : 0 ≤ t) {a : ℕ → ℂ}
    (ha : Summable fun n : ℕ => fractionalPowerEnergyTerm 1 sigma a n) :
    Real.sqrt (∑' n : ℕ,
        fractionalPowerEnergyTerm 1 sigma
          (diagonalSemigroupCoeff
            (unitIntervalLinearizedGrowth p uStar vStar) t a) n) ≤
      Real.exp (-gap * t) *
        Real.sqrt (∑' n : ℕ, fractionalPowerEnergyTerm 1 sigma a n) := by
  have henergy := unitIntervalLinearized_fractionalPowerEnergy_le_exp
    p hgap ht ha
  have hroot := Real.sqrt_le_sqrt henergy
  have hexp : 0 ≤ Real.exp (-gap * t) := Real.exp_nonneg _
  have hbase : 0 ≤ ∑' n : ℕ, fractionalPowerEnergyTerm 1 sigma a n :=
    tsum_nonneg fun n => fractionalPowerEnergyTerm_nonneg 1 sigma a n
  calc
    Real.sqrt (∑' n : ℕ,
        fractionalPowerEnergyTerm 1 sigma
          (diagonalSemigroupCoeff
            (unitIntervalLinearizedGrowth p uStar vStar) t a) n) ≤
        Real.sqrt (Real.exp (-gap * t) ^ 2 *
          (∑' n : ℕ, fractionalPowerEnergyTerm 1 sigma a n)) := hroot
    _ = Real.exp (-gap * t) *
        Real.sqrt (∑' n : ℕ, fractionalPowerEnergyTerm 1 sigma a n) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hexp]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Same-order full-mode propagation preserves fractional-power membership. -/
theorem unitIntervalLinearized_fractionalPower_summable_exp
    (p : CM2Params) {uStar vStar gap sigma t : ℝ}
    (hgap : UnitIntervalLinearSpectralGap p uStar vStar gap)
    (ht : 0 ≤ t) {a : ℕ → ℂ}
    (ha : Summable fun n : ℕ => fractionalPowerEnergyTerm 1 sigma a n) :
    Summable fun n : ℕ =>
      fractionalPowerEnergyTerm 1 sigma
        (diagonalSemigroupCoeff
          (unitIntervalLinearizedGrowth p uStar vStar) t a) n := by
  have hmajor : Summable fun n : ℕ =>
      Real.exp (-gap * t) ^ 2 *
        fractionalPowerEnergyTerm 1 sigma a n :=
    ha.mul_left (Real.exp (-gap * t) ^ 2)
  apply Summable.of_nonneg_of_le
    (fun n => fractionalPowerEnergyTerm_nonneg 1 sigma _ n)
    (fun n => ?_) hmajor
  have hg := hgap.2 n
  have hexp :
      Real.exp (t * unitIntervalLinearizedGrowth p uStar vStar n) ≤
        Real.exp (-gap * t) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hmode :
      (1 + unitIntervalNeumannSpectrum.eigenvalue n) ^ (0 : ℝ) *
          Real.exp (t * unitIntervalLinearizedGrowth p uStar vStar n) ≤
        Real.exp (-gap * t) := by simpa using hexp
  have hleft : 0 ≤
      (1 + unitIntervalNeumannSpectrum.eigenvalue n) ^ (0 : ℝ) *
        Real.exp (t * unitIntervalLinearizedGrowth p uStar vStar n) := by
    positivity
  simpa using
    unitIntervalLinearized_fractionalPowerEnergyTerm_le_of_mode
      p (sigma := sigma) (theta := 0) (t := t)
        (K := Real.exp (-gap * t)) n hmode hleft
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Set Real
open Chemotaxis.IntervalPositiveFloorNonlinearLipschitz
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem paper3FluxExpansionPowerFactor_one_le (p : CM2Params) (uStar : ℝ) :
    1 ≤ paper3FluxExpansionPowerFactor p uStar := by
  exact le_max_left _ _
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem paper3FluxExpansionPowerFactor_nonneg (p : CM2Params) (uStar : ℝ) :
    0 ≤ paper3FluxExpansionPowerFactor p uStar :=
  zero_le_one.trans (paper3FluxExpansionPowerFactor_one_le p uStar)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem paper3FluxExpansionPowerCeiling_pos
    (p : CM2Params) {uStar : ℝ} (huStar : 0 < uStar) :
    0 < paper3FluxExpansionPowerCeiling p uStar := by
  unfold paper3FluxExpansionPowerCeiling
  have hR : 0 ≤ 3 * uStar / 2 := by positivity
  linarith [Real.rpow_nonneg hR p.m]
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.PDE.SectorialOperator
noncomputable section
namespace FullNonlinearRemainderL2Data
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem quadraticConstant_nonneg {rem : ℕ → ℝ}
    (H : FullNonlinearRemainderL2Data rem) :
    0 ≤ H.quadraticConstant := by
  unfold quadraticConstant
  exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    (add_nonneg H.Kchem_nonneg H.Klog_nonneg)
end FullNonlinearRemainderL2Data
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
noncomputable section
namespace FullNonlinearRemainderFluxExpansionData
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Complete one-trajectory route-(a) Nemytskii coefficient estimate. -/
theorem coeffL2Norm_le {rem : ℕ → ℝ}
    (H : FullNonlinearRemainderFluxExpansionData rem) :
    Summable (fun n : ℕ => ‖(rem n : ℂ)‖ ^ 2) ∧
      Chemotaxis.PDE.SectorialOperator.coeffL2Norm
          (fun n => (rem n : ℂ)) ≤
        H.toL2Data.quadraticConstant *
          H.flux.bounds.M * H.flux.bounds.L :=
  H.toL2Data.coeffL2Norm_le
end FullNonlinearRemainderFluxExpansionData
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.PDE
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Pointwise strong-space smoothing bound for the exact Duhamel integrand.
At the terminal endpoint the windowed integrand is zero; on the open window
this is the full-mode `L² -> X^sigma` estimate. -/
theorem paper3StrongDuhamelIntegrand_norm_le
    (p : CM2Params) {a t sigma uStar vStar gap s : ℝ}
    (u v : ℝ → intervalDomainPoint → ℝ)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearSpectralGap p uStar vStar gap)
    (hsigma : 0 < sigma)
    (hN : ∀ r ∈ Set.Ioo a t, Summable fun n : ℕ =>
      ‖((paper3FullModeNonlinearRemainderCoeffM
        p uStar vStar u v r n : ℝ) : ℂ)‖ ^ 2)
    (hs : s ∈ Set.Ioc a t) :
    ‖paper3StrongDuhamelIntegrand p u v heq hgap hsigma hN s‖ ≤
      unitIntervalLinearizedStrongSmoothingConstant
          p uStar vStar gap sigma *
        (t - s) ^ (-sigma) * Real.exp (-(gap / 2) * (t - s)) *
          coeffL2Norm (fun n =>
            ((paper3FullModeNonlinearRemainderCoeffM
              p uStar vStar u v s n : ℝ) : ℂ)) := by
  by_cases hst : s = t
  · subst s
    have hnot : t ∉ Set.Ioo a t := by simp
    have hintegrand : paper3StrongDuhamelIntegrand
        p u v heq hgap hsigma hN t = 0 := by
      ext n
      change paper3StrongDuhamelIntegrand
        p u v heq hgap hsigma hN t n = (0 : ℂ)
      simp [paper3StrongDuhamelIntegrand, weightedCoeffSequence,
        diagonalSemigroupCoeff, paper3WindowedNonlinearCoeff, hnot]
    rw [hintegrand, norm_zero]
    simp only [sub_self]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (unitIntervalLinearizedStrongSmoothingConstant_pos
            p hgap.1 hsigma).le
          (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 0) _))
        (Real.exp_nonneg _))
      (coeffL2Norm_nonneg _)
  · have hsopen : s ∈ Set.Ioo a t :=
      ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩
    have hsmooth := unitIntervalLinearized_fractionalPowerNorm_le_full
      p heq hgap hsigma (sub_pos.mpr hsopen.2) (hN s hsopen)
    have hsourceEq :
        paper3WindowedNonlinearCoeff p uStar vStar a t u v s =
          fun n => ((paper3FullModeNonlinearRemainderCoeffM
            p uStar vStar u v s n : ℝ) : ℂ) := by
      funext n
      simp [paper3WindowedNonlinearCoeff, hsopen]
    rw [show ‖paper3StrongDuhamelIntegrand
          p u v heq hgap hsigma hN s‖ =
        Real.sqrt (∑' n : ℕ, fractionalPowerEnergyTerm 1 sigma
          (diagonalSemigroupCoeff
            (unitIntervalLinearizedGrowth p uStar vStar) (t - s)
            (paper3WindowedNonlinearCoeff
              p uStar vStar a t u v s)) n) by
      exact norm_weightedCoeffToLp _ _ _ _]
    rw [hsourceEq]
    exact hsmooth
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainX2SigmaLocalNemytskiiRadiusGeneralM_pos
    (p : CM2Params) (sigma : ℝ) {uStar : ℝ} (huStar : 0 < uStar) :
    0 < intervalDomainX2SigmaLocalNemytskiiRadiusGeneralM p sigma uStar := by
  unfold intervalDomainX2SigmaLocalNemytskiiRadiusGeneralM
  apply lt_min
  · exact intervalDomainX2SigmaLocalNemytskiiRadius_pos huStar
  · apply one_div_pos.mpr
    exact mul_pos
      (lt_of_lt_of_le zero_lt_one
        (paper3FluxExpansionPowerFactor_one_le p uStar))
      (intervalDomainX2SigmaC1Envelope_pos sigma)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainX2SigmaUniformNemytskiiConstantGeneralM_pos
    (p : CM2Params) (sigma uStar vStar : ℝ)
    (heq : Paper3ConstantEquilibrium p uStar vStar) :
    0 < intervalDomainX2SigmaUniformNemytskiiConstantGeneralM
      p sigma uStar vStar heq := by
  let Csignal := paper3UniformSignalStrongConstant p uStar heq.u_pos
  let Klog := paper3UniformLogisticTaylorConstant p heq
  have hC : 0 < Csignal := by
    simpa [Csignal] using
      paper3UniformSignalStrongConstant_pos p uStar heq.u_pos
  have hKlog : 0 < Klog := by
    simpa [Klog] using paper3UniformLogisticTaylorConstant_pos p heq
  have hU : 0 ≤ paper3FluxExpansionPowerCeiling p uStar := by
    exact (paper3FluxExpansionPowerCeiling_pos p heq.u_pos).le
  have hflux : 0 ≤ paper3FluxExpansionL2ConstantGeneralM
      p uStar vStar Csignal := by
    unfold paper3FluxExpansionL2ConstantGeneralM
    dsimp only
    have hCq : 0 ≤ 2 * p.β * Csignal :=
      mul_nonneg (mul_nonneg (by norm_num) p.hβ) hC.le
    have hK0 : 0 ≤
        |paper3SensitivityFactor p.β vStar| * Csignal +
          |paper3SensitivityFactor p.β vStar| * Csignal +
          (2 * p.β * Csignal) * (2 * Csignal) +
          paper3FluxExpansionPowerCeiling p uStar * (2 * p.β * Csignal) *
            (2 * Csignal) := by
      positivity
    positivity
  have hQ : 0 ≤ paper3FluxExpansionFullQuadraticConstantGeneralM
      p uStar vStar Csignal Klog := by
    unfold paper3FluxExpansionFullQuadraticConstantGeneralM
    positivity
  unfold intervalDomainX2SigmaUniformNemytskiiConstantGeneralM
  dsimp only
  exact mul_pos
    (mul_pos (by linarith)
      (lt_of_lt_of_le zero_lt_one
        (paper3FluxExpansionPowerFactor_one_le p uStar)))
    (sq_pos_of_pos (intervalDomainX2SigmaC1Envelope_pos sigma))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem paper3FullModeNonlinearRemainderCoeffM_uniform_self_bound_generalM
    {p : CM2Params} {sigma uStar vStar : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar) :
    ∀ {T t : ℝ} {u v : ℝ → intervalDomainPoint → ℝ},
      IsPaper2ClassicalSolution intervalDomainM p T u v →
      t ∈ Set.Ioo (0 : ℝ) T →
      IntervalDomainX2SigmaRealizationBounds sigma uStar (u t) →
      intervalDomainX2SigmaDistance sigma uStar (u t) ≤
        intervalDomainX2SigmaLocalNemytskiiRadiusGeneralM p sigma uStar →
      Summable (fun n : ℕ =>
        ‖((paper3FullModeNonlinearRemainderCoeffM
          p uStar vStar u v t n : ℝ) : ℂ)‖ ^ 2) ∧
      Chemotaxis.PDE.SectorialOperator.coeffL2Norm
          (fun n => ((paper3FullModeNonlinearRemainderCoeffM
            p uStar vStar u v t n : ℝ) : ℂ)) ≤
        intervalDomainX2SigmaUniformNemytskiiConstantGeneralM
          p sigma uStar vStar heq *
            intervalDomainX2SigmaDistance sigma uStar (u t) ^ 2 := by
  intro T t u v hsol ht Hreal hsmall
  rcases exists_fullNonlinearRemainderFluxExpansionData_of_X2Sigma_ball_uniform_generalM
      hsol ht heq Hreal hsmall with ⟨H, hM, hL, hconst⟩
  have hcoeff := H.coeffL2Norm_le
  have hQ0 := H.toL2Data.quadraticConstant_nonneg
  let P := paper3FluxExpansionPowerFactor p uStar
  let Cenv := intervalDomainX2SigmaC1Envelope sigma
  let d := intervalDomainX2SigmaDistance sigma uStar (u t)
  rw [hM, hL, hconst] at hcoeff
  refine ⟨hcoeff.1, ?_⟩
  calc
    _ ≤ paper3FluxExpansionFullQuadraticConstantGeneralM p uStar vStar
          (paper3UniformSignalStrongConstant p uStar heq.u_pos)
          (paper3UniformLogisticTaylorConstant p heq) *
        (P * (Cenv * d)) * (Cenv * d) := by
      simpa [P, Cenv, d] using hcoeff.2
    _ ≤ intervalDomainX2SigmaUniformNemytskiiConstantGeneralM
          p sigma uStar vStar heq * d ^ 2 := by
      dsimp [intervalDomainX2SigmaUniformNemytskiiConstantGeneralM, P, Cenv]
      have hP : 0 ≤ paper3FluxExpansionPowerFactor p uStar :=
        paper3FluxExpansionPowerFactor_nonneg p uStar
      have hC : 0 ≤ intervalDomainX2SigmaC1Envelope sigma :=
        (intervalDomainX2SigmaC1Envelope_pos sigma).le
      have hd : 0 ≤ d := by dsimp [d]; exact Real.sqrt_nonneg _
      have hfac : 0 ≤ paper3FluxExpansionPowerFactor p uStar *
          intervalDomainX2SigmaC1Envelope sigma ^ 2 * d ^ 2 := by positivity
      nlinarith [hQ0, hfac]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Strong membership and classical continuity construct the realization
record required by the faithful general-`m` quadratic estimate. -/
theorem paper3FullModeNonlinearRemainderCoeffM_uniform_self_bound_of_mem_generalM
    {p : CM2Params} {sigma uStar vStar : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar) :
    ∀ {T t : ℝ} {u v : ℝ → intervalDomainPoint → ℝ},
      IsPaper2ClassicalSolution intervalDomainM p T u v →
      t ∈ Set.Ioo (0 : ℝ) T →
      3 / 4 < sigma →
      IntervalDomainX2SigmaPerturbation sigma uStar (u t) →
      intervalDomainX2SigmaDistance sigma uStar (u t) ≤
        intervalDomainX2SigmaLocalNemytskiiRadiusGeneralM p sigma uStar →
      Summable (fun n : ℕ =>
        ‖((paper3FullModeNonlinearRemainderCoeffM
          p uStar vStar u v t n : ℝ) : ℂ)‖ ^ 2) ∧
      Chemotaxis.PDE.SectorialOperator.coeffL2Norm
          (fun n => ((paper3FullModeNonlinearRemainderCoeffM
            p uStar vStar u v t n : ℝ) : ℂ)) ≤
        intervalDomainX2SigmaUniformNemytskiiConstantGeneralM
          p sigma uStar vStar heq *
            intervalDomainX2SigmaDistance sigma uStar (u t) ^ 2 := by
  intro T t u v hsol ht hsigma hmem hsmall
  have hcont : Continuous (u t) :=
    Chemotaxis.Paper2.IntervalDomainM.solutionSlice_continuous hsol ht
  have Hreal : IntervalDomainX2SigmaRealizationBounds sigma uStar (u t) :=
    intervalDomainX2SigmaRealizationBounds_of_continuous
      hsigma hcont hmem
  exact paper3FullModeNonlinearRemainderCoeffM_uniform_self_bound_generalM
    heq hsol ht Hreal hsmall
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.PDE
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Each physical strong perturbation coefficient is continuous on compact
positive-time windows. -/
theorem intervalDomainPerturbationCosineCoeff_continuousOn_generalM
    {p : CM2Params} {T a b uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hab : a ≤ b) (hbT : b < T)
    (n : ℕ) :
    ContinuousOn
      (fun s => intervalDomainPerturbationCosineCoeff uStar (u s) n)
      (Set.Icc a b) := by
  have hmodal : ContinuousOn
      (fun s => paper3PerturbationCoeffM u uStar s n) (Set.Icc a b) :=
    (solutionCoeffM_continuousOn hsol ha hab hbT n).sub
      continuousOn_const
  have hcast : ContinuousOn
      (fun s => ((paper3PerturbationCoeffM u uStar s n : ℝ) : ℂ))
      (Set.Icc a b) :=
    Complex.continuous_ofReal.comp_continuousOn hmodal
  refine hcast.congr ?_
  intro s hs
  have hsT : s < T := lt_of_le_of_lt hs.2 hbT
  have hs0 : 0 < s := lt_of_lt_of_le ha hs.1
  have hphi : IntervalIntegrable
      (fun x => intervalDomainLift (u s) x - uStar) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact ((hsol.regularity.2.2.2.2.1 s ⟨hs0, hsT⟩).1.1.continuousOn).sub
      continuousOn_const
  unfold intervalDomainPerturbationCosineCoeff
  exact congrArg (fun r : ℝ => (r : ℂ))
    (paper3PerturbationCoeffM_eq_cosineCoeff_sub_const n hphi).symm
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Strong distance is measurable on a positive-time window as soon as every
slice belongs to the fractional space.  This uses finite-mode approximation
in `CoeffL2`; no unproved product-Borel principle is invoked. -/
theorem intervalDomainX2SigmaDistance_aestronglyMeasurable_restrict_Ioo_generalM
    {p : CM2Params} {T a b sigma uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hab : a ≤ b) (hbT : b < T)
    (hmem : ∀ s ∈ Set.Ioo a b,
      IntervalDomainX2SigmaPerturbation sigma uStar (u s)) :
    AEStronglyMeasurable
      (fun s => intervalDomainX2SigmaDistance sigma uStar (u s))
      (volume.restrict (Set.Ioo a b)) := by
  let c : ℝ → ℕ → ℂ := fun s =>
    if s ∈ Set.Ioo a b then
      intervalDomainPerturbationCosineCoeff uStar (u s)
    else 0
  have hcmem : ∀ s, Summable fun n : ℕ =>
      fractionalPowerEnergyTerm 1 sigma (c s) n := by
    intro s
    by_cases hs : s ∈ Set.Ioo a b
    · have hceq : c s =
          intervalDomainPerturbationCosineCoeff uStar (u s) := by
        dsimp [c]
        rw [if_pos hs]
      rw [hceq]
      exact hmem s hs
    · have hceq : c s = 0 := by
        dsimp [c]
        rw [if_neg hs]
      rw [hceq]
      simp [fractionalPowerEnergyTerm]
  have hcoordAE : ∀ n : ℕ, AEStronglyMeasurable
      (fun s => weightedCoeffSequence 1 sigma (c s) n)
      (volume.restrict (Set.Ioo a b)) := by
    intro n
    let actual : ℝ → ℂ := fun s => weightedCoeffSequence 1 sigma
      (intervalDomainPerturbationCosineCoeff uStar (u s)) n
    have hcoeff := intervalDomainPerturbationCosineCoeff_continuousOn_generalM
      (uStar := uStar) hsol ha hab hbT n
    have hactual : ContinuousOn actual (Set.Icc a b) := by
      unfold actual weightedCoeffSequence
      exact continuousOn_const.mul hcoeff
    have haeActual : AEStronglyMeasurable actual
        (volume.restrict (Set.Ioo a b)) :=
      (hactual.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioo
    refine haeActual.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hceq : c s =
        intervalDomainPerturbationCosineCoeff uStar (u s) := by
      dsimp [c]
      rw [if_pos hs]
    rw [hceq]
  have hvec : AEStronglyMeasurable
      (fun s => weightedCoeffToLp 1 sigma (c s) (hcmem s))
      (volume.restrict (Set.Ioo a b)) :=
    aestronglyMeasurable_weightedCoeffToLp_of_ae
      1 sigma c hcmem hcoordAE
  have hnorm := continuous_norm.comp_aestronglyMeasurable hvec
  refine hnorm.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hceq : c s =
      intervalDomainPerturbationCosineCoeff uStar (u s) := by
    dsimp [c]
    rw [if_pos hs]
  rw [norm_weightedCoeffToLp]
  rw [hceq]
  rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The scalar quadratic convolution appearing in the strong Duhamel bound is
integrable on every positive window on which the trajectory stays in a fixed
strong ball. -/
theorem paper3StrongQuadraticKernel_intervalIntegrable_of_local_ball_generalM
    {p : CM2Params} {T a t sigma uStar vStar gap K R : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hat : a ≤ t) (htT : t < T)
    (hgap : UnitIntervalLinearSpectralGap p uStar vStar gap)
    (hsigma : 0 < sigma) (hsigma1 : sigma < 1)
    (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hmem : ∀ s ∈ Set.Ioo a t,
      IntervalDomainX2SigmaPerturbation sigma uStar (u s))
    (hsmall : ∀ s ∈ Set.Ioo a t,
      intervalDomainX2SigmaDistance sigma uStar (u s) ≤ R) :
    IntervalIntegrable
      (fun s =>
        unitIntervalLinearizedStrongSmoothingConstant
            p uStar vStar gap sigma *
          (t - s) ^ (-sigma) *
          Real.exp (-(gap / 2) * (t - s)) *
            (K * intervalDomainX2SigmaDistance sigma uStar (u s) ^ 2))
      volume a t := by
  let C := unitIntervalLinearizedStrongSmoothingConstant
    p uStar vStar gap sigma
  let size : ℝ → ℝ := fun s =>
    intervalDomainX2SigmaDistance sigma uStar (u s)
  let source : ℝ → ℝ := fun s =>
    C * (t - s) ^ (-sigma) * Real.exp (-(gap / 2) * (t - s)) *
      (K * size s ^ 2)
  let major : ℝ → ℝ := fun s =>
    (K * R ^ 2) *
      Chemotaxis.PDE.restartedSmoothingKernel C sigma (gap / 2) (t - s)
  have hC : 0 < C := by
    simpa [C] using unitIntervalLinearizedStrongSmoothingConstant_pos
      p hgap.1 hsigma
  have hsizeAE : AEStronglyMeasurable size
      (volume.restrict (Set.Ioo a t)) := by
    simpa [size] using
      intervalDomainX2SigmaDistance_aestronglyMeasurable_restrict_Ioo_generalM
        hsol ha hat htT hmem
  have hkernelCont : ContinuousOn
      (fun s => C * (t - s) ^ (-sigma) *
        Real.exp (-(gap / 2) * (t - s))) (Set.Ioo a t) := by
    have hbase : ContinuousOn (fun s : ℝ => t - s) (Set.Ioo a t) :=
      (continuous_const.sub continuous_id).continuousOn
    have hrpow : ContinuousOn (fun s : ℝ => (t - s) ^ (-sigma))
        (Set.Ioo a t) :=
      hbase.rpow_const (fun s hs => Or.inl (sub_ne_zero.mpr (ne_of_gt hs.2)))
    exact (continuousOn_const.mul hrpow).mul (by fun_prop)
  have hkernelAE : AEStronglyMeasurable
      (fun s => C * (t - s) ^ (-sigma) *
        Real.exp (-(gap / 2) * (t - s)))
      (volume.restrict (Set.Ioo a t)) :=
    hkernelCont.aestronglyMeasurable measurableSet_Ioo
  have hsourceAE : AEStronglyMeasurable source
      (volume.restrict (Set.Ioo a t)) := by
    have hprod := hkernelAE.mul ((hsizeAE.pow 2).const_mul K)
    refine hprod.congr ?_
    filter_upwards [] with s
    dsimp [source, size]
  have hkernel : IntervalIntegrable
      (Chemotaxis.PDE.restartedSmoothingKernel C sigma (gap / 2))
      volume 0 (t - a) :=
    Chemotaxis.PDE.restartedSmoothingKernel_intervalIntegrable_positive
      hsigma hsigma1 (by linarith [hgap.1]) (sub_nonneg.mpr hat)
  have hkernelComp : IntervalIntegrable
      (fun s => Chemotaxis.PDE.restartedSmoothingKernel
        C sigma (gap / 2) (t - s)) volume a t := by
    simpa using (hkernel.comp_sub_left t).symm
  have hmajor : IntervalIntegrable major volume a t := by
    simpa [major] using hkernelComp.const_mul (K * R ^ 2)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hat]
  apply Integrable.mono'
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hat).mp hmajor)
    hsourceAE
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hsize0 : 0 ≤ size s := by
    dsimp [size, intervalDomainX2SigmaDistance]
    exact Real.sqrt_nonneg _
  have hsq : size s ^ 2 ≤ R ^ 2 := by
    nlinarith [hsmall s hs]
  have hsource0 : 0 ≤ source s := by
    dsimp [source]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg hC.le
          (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _))
        (Real.exp_nonneg _))
      (mul_nonneg hK (sq_nonneg _))
  rw [Real.norm_eq_abs, abs_of_nonneg hsource0]
  dsimp [source, major, Chemotaxis.PDE.restartedSmoothingKernel]
  have hrpow : 0 ≤ (t - s) ^ (-sigma) :=
    Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _
  have hexp : 0 ≤ Real.exp (-(gap / 2) * (t - s)) := Real.exp_nonneg _
  have hfactor : 0 ≤ C * (t - s) ^ (-sigma) *
      Real.exp (-(gap / 2) * (t - s)) := by positivity
  calc
    C * (t - s) ^ (-sigma) * Real.exp (-(gap / 2) * (t - s)) *
        (K * size s ^ 2) ≤
      C * (t - s) ^ (-sigma) * Real.exp (-(gap / 2) * (t - s)) *
        (K * R ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsq hK) hfactor
    _ ≤ (K * R ^ 2) *
        (C * (1 + (t - s) ^ (-sigma)) *
          Real.exp (-(gap / 2) * (t - s))) := by
      have hone : (t - s) ^ (-sigma) ≤ 1 + (t - s) ^ (-sigma) := by
        linarith
      nlinarith [mul_nonneg hK (sq_nonneg R),
        mul_nonneg hC.le hexp,
        mul_nonneg (add_nonneg zero_le_one hrpow) hexp]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Exact positive-time restart formula in the complete strong coefficient
space.  The only remaining Bochner premise is interval integrability of the
explicit integrand; it is discharged quantitatively below. -/
theorem paper3StrongDuhamel_restart_eq_generalM
    {p : CM2Params} {T a t sigma uStar vStar gap : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hat : a ≤ t) (htT : t < T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearSpectralGap p uStar vStar gap)
    (hsigma : 0 < sigma)
    (hma : IntervalDomainX2SigmaPerturbation sigma uStar (u a))
    (hmt : IntervalDomainX2SigmaPerturbation sigma uStar (u t))
    (hN : ∀ s ∈ Set.Ioo a t, Summable fun n : ℕ =>
      ‖((paper3FullModeNonlinearRemainderCoeffM
        p uStar vStar u v s n : ℝ) : ℂ)‖ ^ 2)
    (hint : IntervalIntegrable
      (paper3StrongDuhamelIntegrand p u v heq hgap hsigma hN)
      volume a t) :
    weightedCoeffToLp 1 sigma
        (intervalDomainPerturbationCosineCoeff uStar (u t)) hmt =
      weightedCoeffToLp 1 sigma
          (diagonalSemigroupCoeff
            (unitIntervalLinearizedGrowth p uStar vStar) (t - a)
            (intervalDomainPerturbationCosineCoeff uStar (u a)))
          (unitIntervalLinearized_fractionalPower_summable_exp
            p hgap (sub_nonneg.mpr hat) hma) +
        ∫ s in a..t,
          paper3StrongDuhamelIntegrand p u v heq hgap hsigma hN s := by
  have haT : a < T := lt_of_le_of_lt hat htT
  have ht0 : 0 < t := lt_of_lt_of_le ha hat
  have hphiA : IntervalIntegrable
      (fun x => intervalDomainLift (u a) x - uStar) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact ((hsol.regularity.2.2.2.2.1 a ⟨ha, haT⟩).1.1.continuousOn).sub
      continuousOn_const
  have hphiT : IntervalIntegrable
      (fun x => intervalDomainLift (u t) x - uStar) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact ((hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).1.1.continuousOn).sub
      continuousOn_const
  apply weightedCoeffToLp_mild_eq
    (hsource := paper3WindowedNonlinearCoeff_X2SigmaSummable
      p u v heq hgap hsigma hN)
    (hint := hint)
  intro n
  have hmodal := paper3PerturbationCoeffM_full_restart
    (uStar := uStar) (vStar := vStar) hsol ha hat htT n
  have hcast := congrArg (fun r : ℝ => (r : ℂ)) hmodal
  push_cast at hcast
  rw [← intervalIntegral.integral_ofReal] at hcast
  have hwindow :
      (∫ s in a..t,
        diagonalSemigroupCoeff
          (unitIntervalLinearizedGrowth p uStar vStar) (t - s)
          (paper3WindowedNonlinearCoeff p uStar vStar a t u v s) n) =
      ∫ s in a..t,
        ((Real.exp ((t - s) *
              unitIntervalLinearizedGrowth p uStar vStar n) *
            paper3FullModeNonlinearRemainderCoeffM
              p uStar vStar u v s n : ℝ) : ℂ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne t] with s hst hs
    rw [Set.uIoc_of_le hat] at hs
    have hsopen : s ∈ Set.Ioo a t := ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩
    simp [diagonalSemigroupCoeff, paper3WindowedNonlinearCoeff, hsopen]
  rw [hwindow]
  unfold intervalDomainPerturbationCosineCoeff
  unfold diagonalSemigroupCoeff
  simp only
  rw [← paper3PerturbationCoeffM_eq_cosineCoeff_sub_const n hphiT,
    ← paper3PerturbationCoeffM_eq_cosineCoeff_sub_const n hphiA]
  simpa [diagonalSemigroupCoeff] using hcast
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The exact restart identity yields the singular quadratic strong-norm
Duhamel inequality used by the weighted bootstrap.  `B` is only a qualitative
local bound needed to establish Bochner integrability; the displayed estimate
uses the sharper trajectory-dependent quadratic bound. -/
theorem paper3StrongDuhamel_restart_quadratic_norm_le_generalM
    {p : CM2Params} {T a t sigma uStar vStar gap B K : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ} {size : ℝ → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hat : a ≤ t) (htT : t < T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearSpectralGap p uStar vStar gap)
    (hsigma : 0 < sigma) (hsigma1 : sigma < 1)
    (hma : IntervalDomainX2SigmaPerturbation sigma uStar (u a))
    (hmt : IntervalDomainX2SigmaPerturbation sigma uStar (u t))
    (hN : ∀ s ∈ Set.Ioo a t, Summable fun n : ℕ =>
      ‖((paper3FullModeNonlinearRemainderCoeffM
        p uStar vStar u v s n : ℝ) : ℂ)‖ ^ 2)
    (hB : 0 ≤ B)
    (hNnormB : ∀ s ∈ Set.Ioo a t,
      coeffL2Norm (fun n =>
        ((paper3FullModeNonlinearRemainderCoeffM
          p uStar vStar u v s n : ℝ) : ℂ)) ≤ B)
    (hK : 0 ≤ K)
    (hNquad : ∀ s ∈ Set.Ioo a t,
      coeffL2Norm (fun n =>
        ((paper3FullModeNonlinearRemainderCoeffM
          p uStar vStar u v s n : ℝ) : ℂ)) ≤ K * size s ^ 2)
    (hquadInt : IntervalIntegrable
      (fun s =>
        unitIntervalLinearizedStrongSmoothingConstant
            p uStar vStar gap sigma *
          (t - s) ^ (-sigma) *
          Real.exp (-(gap / 2) * (t - s)) * (K * size s ^ 2))
      volume a t) :
    intervalDomainX2SigmaDistance sigma uStar (u t) ≤
      Real.exp (-gap * (t - a)) *
          intervalDomainX2SigmaDistance sigma uStar (u a) +
        ∫ s in a..t,
          unitIntervalLinearizedStrongSmoothingConstant
              p uStar vStar gap sigma *
            (t - s) ^ (-sigma) *
            Real.exp (-(gap / 2) * (t - s)) * (K * size s ^ 2) := by
  have hint := paper3StrongDuhamelIntegrand_intervalIntegrable_generalM
    hsol ha hat htT heq hgap hsigma hsigma1 hN hB hNnormB
  have hmild := paper3StrongDuhamel_restart_eq_generalM
    hsol ha hat htT heq hgap hsigma hma hmt hN hint
  let linear : CoeffL2 := weightedCoeffToLp 1 sigma
    (diagonalSemigroupCoeff
      (unitIntervalLinearizedGrowth p uStar vStar) (t - a)
      (intervalDomainPerturbationCosineCoeff uStar (u a)))
    (unitIntervalLinearized_fractionalPower_summable_exp
      p hgap (sub_nonneg.mpr hat) hma)
  have hlinear : ‖linear‖ ≤ Real.exp (-gap * (t - a)) *
      intervalDomainX2SigmaDistance sigma uStar (u a) := by
    rw [show ‖linear‖ = Real.sqrt (∑' n : ℕ,
        fractionalPowerEnergyTerm 1 sigma
          (diagonalSemigroupCoeff
            (unitIntervalLinearizedGrowth p uStar vStar) (t - a)
            (intervalDomainPerturbationCosineCoeff uStar (u a))) n) by
      exact norm_weightedCoeffToLp _ _ _ _]
    simpa [intervalDomainX2SigmaDistance] using
      unitIntervalLinearized_fractionalPowerNorm_le_exp
        p hgap (sub_nonneg.mpr hat) hma
  have hintegral :
      ‖∫ s in a..t,
          paper3StrongDuhamelIntegrand p u v heq hgap hsigma hN s‖ ≤
        ∫ s in a..t,
          unitIntervalLinearizedStrongSmoothingConstant
              p uStar vStar gap sigma *
            (t - s) ^ (-sigma) *
            Real.exp (-(gap / 2) * (t - s)) * (K * size s ^ 2) := by
    apply intervalIntegral.norm_integral_le_of_norm_le hat
      (Filter.Eventually.of_forall fun s hs => ?_) hquadInt
    by_cases hst : s = t
    · subst s
      have hnot : t ∉ Set.Ioo a t := by simp
      have hintegrand : paper3StrongDuhamelIntegrand
          p u v heq hgap hsigma hN t = 0 := by
        ext n
        change paper3StrongDuhamelIntegrand
          p u v heq hgap hsigma hN t n = (0 : ℂ)
        simp [paper3StrongDuhamelIntegrand, weightedCoeffSequence,
          diagonalSemigroupCoeff, paper3WindowedNonlinearCoeff, hnot]
      rw [hintegrand, norm_zero]
      exact mul_nonneg
        (mul_nonneg
          (mul_nonneg
            (unitIntervalLinearizedStrongSmoothingConstant_pos
              p hgap.1 hsigma).le
            (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _))
          (Real.exp_nonneg _))
        (mul_nonneg hK (sq_nonneg _))
    · have hsopen : s ∈ Set.Ioo a t :=
        ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩
      have hsmooth := paper3StrongDuhamelIntegrand_norm_le
        p u v heq hgap hsigma hN hs
      exact hsmooth.trans (mul_le_mul_of_nonneg_left
        (hNquad s hsopen)
        (mul_nonneg
          (mul_nonneg
            (unitIntervalLinearizedStrongSmoothingConstant_pos
              p hgap.1 hsigma).le
            (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _))
          (Real.exp_nonneg _)))
  rw [show intervalDomainX2SigmaDistance sigma uStar (u t) =
      ‖weightedCoeffToLp 1 sigma
        (intervalDomainPerturbationCosineCoeff uStar (u t)) hmt‖ by
    symm
    simpa [intervalDomainX2SigmaDistance] using
      norm_weightedCoeffToLp 1 sigma
        (intervalDomainPerturbationCosineCoeff uStar (u t)) hmt]
  rw [hmild]
  exact (norm_add_le _ _).trans (add_le_add hlinear hintegral)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Actual local strong Duhamel inequality for the faithful chemotaxis
nonlinearity.  The premise is the load-bearing positivity/Nemytskii ball on
the open integration window; the terminal slice itself is not used by the
nonlinear source estimate. -/
theorem paper3StrongDuhamel_restart_actual_local_norm_le_generalM
    {p : CM2Params} {T a t sigma uStar vStar gap : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hat : a ≤ t) (htT : t < T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearSpectralGap p uStar vStar gap)
    (hsigmaStrong : 3 / 4 < sigma) (hsigma1 : sigma < 1)
    (hmem : ∀ s ∈ Set.Icc a t,
      IntervalDomainX2SigmaPerturbation sigma uStar (u s))
    (hsmall : ∀ s ∈ Set.Ioo a t,
      intervalDomainX2SigmaDistance sigma uStar (u s) ≤
        intervalDomainX2SigmaLocalNemytskiiRadiusGeneralM p sigma uStar) :
    intervalDomainX2SigmaDistance sigma uStar (u t) ≤
      Real.exp (-gap * (t - a)) *
          intervalDomainX2SigmaDistance sigma uStar (u a) +
        ∫ s in a..t,
          unitIntervalLinearizedStrongSmoothingConstant
              p uStar vStar gap sigma *
            (t - s) ^ (-sigma) *
            Real.exp (-(gap / 2) * (t - s)) *
            (intervalDomainX2SigmaUniformNemytskiiConstantGeneralM
                p sigma uStar vStar heq *
              intervalDomainX2SigmaDistance sigma uStar (u s) ^ 2) := by
  have hsigma : 0 < sigma := by linarith
  let K := intervalDomainX2SigmaUniformNemytskiiConstantGeneralM
    p sigma uStar vStar heq
  let R := intervalDomainX2SigmaLocalNemytskiiRadiusGeneralM p sigma uStar
  have hK : 0 ≤ K := by
    exact (intervalDomainX2SigmaUniformNemytskiiConstantGeneralM_pos
      p sigma uStar vStar heq).le
  have hR : 0 ≤ R := by
    exact (intervalDomainX2SigmaLocalNemytskiiRadiusGeneralM_pos p sigma heq.u_pos).le
  have hNdata : ∀ s ∈ Set.Ioo a t,
      Summable (fun n : ℕ =>
        ‖((paper3FullModeNonlinearRemainderCoeffM
          p uStar vStar u v s n : ℝ) : ℂ)‖ ^ 2) ∧
      coeffL2Norm (fun n =>
        ((paper3FullModeNonlinearRemainderCoeffM
          p uStar vStar u v s n : ℝ) : ℂ)) ≤
        K * intervalDomainX2SigmaDistance sigma uStar (u s) ^ 2 := by
    intro s hs
    have hsTime : s ∈ Set.Ioo (0 : ℝ) T :=
      ⟨lt_trans ha hs.1, lt_trans hs.2 htT⟩
    have hmems := hmem s (Set.Ioo_subset_Icc_self hs)
    have hsmallS : intervalDomainX2SigmaDistance sigma uStar (u s) ≤
        intervalDomainX2SigmaLocalNemytskiiRadiusGeneralM p sigma uStar := hsmall s hs
    simpa [K] using
      paper3FullModeNonlinearRemainderCoeffM_uniform_self_bound_of_mem_generalM
        heq hsol hsTime hsigmaStrong hmems hsmallS
  let B := K * R ^ 2
  have hB : 0 ≤ B := mul_nonneg hK (sq_nonneg R)
  have hNnormB : ∀ s ∈ Set.Ioo a t,
      coeffL2Norm (fun n =>
        ((paper3FullModeNonlinearRemainderCoeffM
          p uStar vStar u v s n : ℝ) : ℂ)) ≤ B := by
    intro s hs
    have hd0 : 0 ≤ intervalDomainX2SigmaDistance sigma uStar (u s) :=
      Real.sqrt_nonneg _
    have hsq : intervalDomainX2SigmaDistance sigma uStar (u s) ^ 2 ≤
        R ^ 2 := by
      nlinarith [hsmall s hs]
    exact (hNdata s hs).2.trans
      (mul_le_mul_of_nonneg_left hsq hK)
  have hquadInt :=
    paper3StrongQuadraticKernel_intervalIntegrable_of_local_ball_generalM
      hsol ha hat htT hgap hsigma hsigma1 hK hR
      (fun s hs => hmem s (Set.Ioo_subset_Icc_self hs)) hsmall
  have hbase := paper3StrongDuhamel_restart_quadratic_norm_le_generalM
    hsol ha hat htT heq hgap hsigma hsigma1
    (hmem a ⟨le_rfl, hat⟩) (hmem t ⟨hat, le_rfl⟩)
    (fun s hs => (hNdata s hs).1) hB hNnormB hK
    (fun s hs => (hNdata s hs).2) hquadInt
  simpa [K] using hbase
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Filter
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A continuous scalar orbit can be multiplied into the integrable
`(t-s)^(-theta)` Duhamel singularity.  No a priori global bound is needed:
continuity on each compact time interval supplies the bounded multiplier. -/
theorem singularQuadraticSource_intervalIntegrable_of_continuous
    {size : ℝ → ℝ} {theta omega t : ℝ}
    (htheta1 : theta < 1) (ht : 0 ≤ t)
    (hcont : ContinuousOn size (Set.Ici (0 : ℝ))) :
    IntervalIntegrable
      (fun s : ℝ =>
        (t - s) ^ (-theta) * Real.exp (-omega * (t - s)) * size s ^ 2)
      volume 0 t := by
  have hpow : IntervalIntegrable (fun r : ℝ => r ^ (-theta)) volume 0 t :=
    rpow_neg_intervalIntegrable htheta1
  have hpowComp : IntervalIntegrable (fun s : ℝ => (t - s) ^ (-theta))
      volume 0 t := by
    simpa using (hpow.comp_sub_left t).symm
  have hexp : ContinuousOn (fun s : ℝ => Real.exp (-omega * (t - s)))
      (Set.uIcc (0 : ℝ) t) := by
    fun_prop
  have hkernel := hpowComp.mul_continuousOn hexp
  have hsize : ContinuousOn (fun s : ℝ => size s ^ 2)
      (Set.uIcc (0 : ℝ) t) := by
    rw [Set.uIcc_of_le ht]
    exact (hcont.mono (fun s hs => hs.1)).pow 2
  simpa [mul_assoc] using hkernel.mul_continuousOn hsize
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalChiNegH1EnergyIdentity
open Chemotaxis.PDE
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
@[simp] theorem intervalDomainMStrongCoeffTrajectory_of_mem
    {p : CM2Params} {T sigma uStar t : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hsigma1 : sigma < 1) (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    intervalDomainMStrongCoeffTrajectory p T sigma uStar hsigma1 u v hsol t =
      weightedCoeffToLp 1 sigma
        (intervalDomainPerturbationCosineCoeff uStar (u t))
        (intervalDomainMX2SigmaPerturbation_of_classical_positive
          hsol ht hsigma1.le) := by
  simp only [intervalDomainMStrongCoeffTrajectory, dif_pos ht]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On each compact positive-time slab the faithful general-`m` perturbation
is continuous in the complete `X_2^sigma` coefficient realization. -/
theorem intervalDomainMStrongCoeffTrajectory_continuousOn_strictSlab
    {p : CM2Params} {T sigma uStar a b : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hab : a ≤ b) (hbT : b < T)
    (hsigma1 : sigma < 1) :
    ContinuousOn
      (intervalDomainMStrongCoeffTrajectory
        p T sigma uStar hsigma1 u v hsol) (Set.Icc a b) := by
  rcases exists_paper3UxxPhysicalRepGeneralM_continuousOn_strictSlab
      hsol ha hab hbT with ⟨F, hFJoint, hFEq⟩
  let K : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hsub : K ⊆ Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1 := by
    intro z hz
    exact ⟨⟨lt_of_lt_of_le ha hz.1.1, lt_of_le_of_lt hz.1.2 hbT⟩, hz.2⟩
  have huJoint : ContinuousOn
      (Function.uncurry (fun r x => intervalDomainLift (u r) x)) K :=
    hsol.regularity.2.2.2.2.2.2.1.mono hsub
  have huUC : UniformContinuousOn
      (Function.uncurry (fun r x => intervalDomainLift (u r) x)) K :=
    hK.uniformContinuousOn_of_continuous huJoint
  have hFUC : UniformContinuousOn (Function.uncurry F) K :=
    hK.uniformContinuousOn_of_continuous hFJoint
  rw [Metric.uniformContinuousOn_iff] at huUC hFUC
  rw [Metric.continuousOn_iff]
  intro t ht eps heps
  let eta : ℝ := eps / 5
  have heta : 0 < eta := by dsimp [eta]; linarith
  obtain ⟨δu, hδu, huMod⟩ := huUC eta heta
  obtain ⟨δF, hδF, hFMod⟩ := hFUC eta heta
  refine ⟨min δu δF, lt_min hδu hδF, ?_⟩
  intro s hs hst
  have htPos : t ∈ Set.Ioo (0 : ℝ) T :=
    ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hbT⟩
  have hsPos : s ∈ Set.Ioo (0 : ℝ) T :=
    ⟨lt_of_lt_of_le ha hs.1, lt_of_le_of_lt hs.2 hbT⟩
  have hstu : dist s t < δu := lt_of_lt_of_le hst (min_le_left _ _)
  have hstF : dist s t < δF := lt_of_lt_of_le hst (min_le_right _ _)
  have huBound : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |intervalDomainLift (u s) x - intervalDomainLift (u t) x| ≤ eta := by
    intro x hx
    have hdist : dist ((s, x) : ℝ × ℝ) ((t, x) : ℝ × ℝ) < δu := by
      rw [Prod.dist_eq]
      simpa using hstu
    have h := huMod (s, x) ⟨hs, hx⟩ (t, x) ⟨ht, hx⟩ hdist
    simpa [Function.uncurry, Real.dist_eq] using h.le
  have huxxBound : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |F s x - F t x| ≤ eta := by
    intro x hx
    have hdist : dist ((s, x) : ℝ × ℝ) ((t, x) : ℝ × ℝ) < δF := by
      rw [Prod.dist_eq]
      simpa using hstF
    have h := hFMod (s, x) ⟨hs, hx⟩ (t, x) ⟨ht, hx⟩ hdist
    change dist (F s x) (F t x) < eta at h
    rw [Real.dist_eq] at h
    exact h.le
  have hFs : ContinuousOn (F s) (Set.Icc (0 : ℝ) 1) := by
    exact hFJoint.comp (continuousOn_const.prodMk continuousOn_id)
      (fun x hx => ⟨hs, hx⟩)
  have hFt : ContinuousOn (F t) (Set.Icc (0 : ℝ) 1) := by
    exact hFJoint.comp (continuousOn_const.prodMk continuousOn_id)
      (fun x hx => ⟨ht, hx⟩)
  rw [intervalDomainMStrongCoeffTrajectory_of_mem hsol hsigma1 hsPos,
    intervalDomainMStrongCoeffTrajectory_of_mem hsol hsigma1 htPos,
    dist_eq_norm]
  have hnorm := weightedPerturbationCoeff_sub_norm_le_of_value_uxx_bounds_generalM
    (uStar := uStar) hsol hsPos htPos hsigma1.le heta.le
      hFs hFt (hFEq s hs) (hFEq t ht) huBound huxxBound
  exact hnorm.trans_lt (by dsimp [eta]; linarith)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainMX2SigmaDistance_continuousOn_strictSlab
    {p : CM2Params} {T sigma uStar a b : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hab : a ≤ b) (hbT : b < T)
    (hsigma1 : sigma < 1) :
    ContinuousOn (fun t => intervalDomainX2SigmaDistance sigma uStar (u t))
      (Set.Icc a b) := by
  have hvec := intervalDomainMStrongCoeffTrajectory_continuousOn_strictSlab
    (uStar := uStar) hsol ha hab hbT hsigma1
  have hnorm := continuous_norm.comp_continuousOn hvec
  refine hnorm.congr ?_
  intro t ht
  have htPos : t ∈ Set.Ioo (0 : ℝ) T :=
    ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hbT⟩
  change intervalDomainX2SigmaDistance sigma uStar (u t) =
    ‖intervalDomainMStrongCoeffTrajectory
      p T sigma uStar hsigma1 u v hsol t‖
  rw [intervalDomainMStrongCoeffTrajectory_of_mem hsol hsigma1 htPos]
  erw [norm_weightedCoeffToLp]
  rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainMX2SigmaDistance_continuousOn_positive
    {p : CM2Params} {T sigma uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hsigma1 : sigma < 1) :
    ContinuousOn (fun t => intervalDomainX2SigmaDistance sigma uStar (u t))
      (Set.Ioo (0 : ℝ) T) := by
  intro t ht
  let a : ℝ := t / 2
  let b : ℝ := (t + T) / 2
  have ha : 0 < a := by dsimp [a]; linarith [ht.1]
  have hab : a ≤ b := by dsimp [a, b]; linarith [ht.1, ht.2]
  have hbT : b < T := by dsimp [b]; linarith [ht.2]
  have hat : a < t := by dsimp [a]; linarith [ht.1]
  have htb : t < b := by dsimp [b]; linarith [ht.2]
  have hslab := intervalDomainMX2SigmaDistance_continuousOn_strictSlab
    (uStar := uStar) hsol ha hab hbT hsigma1
  have hatmem : Set.Icc a b ∈ nhds t := Icc_mem_nhds hat htb
  exact (hslab.continuousAt hatmem).continuousWithinAt
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Filter
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A global classical orbit has continuous `X_2^sigma` size at every
strictly positive time. -/
theorem intervalDomainX2SigmaDistance_continuousOn_global_positive_generalM
    {p : CM2Params} {sigma uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    (hsigma1 : sigma < 1) :
    ContinuousOn
      (fun t => intervalDomainX2SigmaDistance sigma uStar (u t))
      (Set.Ioi (0 : ℝ)) := by
  intro t ht
  have ht0 : 0 < t := by simpa only [Set.mem_Ioi] using ht
  let T : ℝ := t + 1
  have hT : 0 < T := by dsimp [T]; linarith
  have htT : t < T := by dsimp [T]; linarith
  have htmem : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hlocal := intervalDomainMX2SigmaDistance_continuousOn_positive
    (uStar := uStar) (hglobal T hT) hsigma1
  exact (hlocal.continuousAt (isOpen_Ioo.mem_nhds htmem)).continuousWithinAt
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Translating a global positive-time orbit to a positive restart produces a
continuous scalar trajectory on the closed half-line. -/
theorem intervalDomainX2SigmaDistance_shift_continuousOn_Ici_generalM
    {p : CM2Params} {sigma uStar a : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    (hsigma1 : sigma < 1) (ha : 0 < a) :
    ContinuousOn
      (fun tau => intervalDomainX2SigmaDistance sigma uStar (u (a + tau)))
      (Set.Ici (0 : ℝ)) := by
  have hpositive := intervalDomainX2SigmaDistance_continuousOn_global_positive_generalM
    (uStar := uStar) hglobal hsigma1
  exact hpositive.comp
    (continuousOn_const.add continuousOn_id)
    (fun tau htau => by
      change 0 < a + tau
      have htau0 : 0 ≤ tau := by simpa only [Set.mem_Ici] using htau
      linarith)
end
end Chemotaxis.Paper3
end

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set Filter
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint

theorem solution
    {p : CM2Params} {sigma uStar vStar gap a radius : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    (ha : 0 < a)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearSpectralGap p uStar vStar gap)
    (hsigmaStrong : 3 / 4 < sigma) (hsigma1 : sigma < 1)
    (hradius : 0 < radius)
    (hradiusPositivity :
      radius ≤ intervalDomainX2SigmaLocalNemytskiiRadiusGeneralM p sigma uStar)
    (hquadratic :
      (unitIntervalLinearizedStrongSmoothingConstant
          p uStar vStar gap sigma *
        intervalDomainX2SigmaUniformNemytskiiConstantGeneralM
          p sigma uStar vStar heq) * radius ^ 2 *
          reservedSingularKernelMass sigma (gap / 2 - gap / 4) ≤
        radius / 4)
    (hrestart :
      intervalDomainX2SigmaDistance sigma uStar (u a) ≤ radius / 2) :
    ∀ tau, 0 ≤ tau →
      intervalDomainX2SigmaDistance sigma uStar (u (a + tau)) ≤
        radius * Real.exp (-(gap / 4) * tau) := by
  let size : ℝ → ℝ := fun tau =>
    intervalDomainX2SigmaDistance sigma uStar (u (a + tau))
  let C : ℝ := unitIntervalLinearizedStrongSmoothingConstant
    p uStar vStar gap sigma
  let K : ℝ := intervalDomainX2SigmaUniformNemytskiiConstantGeneralM
    p sigma uStar vStar heq
  let positivityRadius : ℝ :=
    intervalDomainX2SigmaLocalNemytskiiRadiusGeneralM p sigma uStar
  have hsigma0 : 0 < sigma := by linarith
  have hgap0 : 0 < gap := hgap.1
  have hC0 : 0 < C := by
    simpa [C] using unitIntervalLinearizedStrongSmoothingConstant_pos
      p hgap0 hsigma0
  have hK0 : 0 < K := by
    simpa [K] using
      intervalDomainX2SigmaUniformNemytskiiConstantGeneralM_pos
        p sigma uStar vStar heq
  have hposRadius0 : 0 < positivityRadius := by
    simpa [positivityRadius] using
      intervalDomainX2SigmaLocalNemytskiiRadiusGeneralM_pos p sigma heq.u_pos
  have hsizeCont : ContinuousOn size (Set.Ici (0 : ℝ)) := by
    simpa [size] using
      intervalDomainX2SigmaDistance_shift_continuousOn_Ici_generalM
        (uStar := uStar) hglobal hsigma1 ha
  let H : WeightedQuadraticDuhamelData size :=
    { theta := sigma
      smoothingRate := gap / 2
      delta := gap
      rate := gap / 4
      linearConst := 1
      nonlinearConst := C * K
      datum := size 0
      radius := radius
      positivityRadius := positivityRadius
      theta_pos := hsigma0
      theta_lt_one := hsigma1
      rate_pos := by linarith
      rate_lt_smoothingRate := by linarith
      rate_le_delta := by linarith
      linearConst_nonneg := by norm_num
      nonlinearConst_nonneg := mul_nonneg hC0.le hK0.le
      datum_nonneg := by
        dsimp [size]
        exact Real.sqrt_nonneg _
      radius_pos := hradius
      positivityRadius_pos := hposRadius0
      radius_le_positivityRadius := by
        simpa [positivityRadius] using hradiusPositivity
      size_nonneg := by
        intro tau _htau
        dsimp [size]
        exact Real.sqrt_nonneg _
      size_continuous := hsizeCont
      source_integrable := by
        intro tau htau
        exact singularQuadraticSource_intervalIntegrable_of_continuous
          hsigma1 htau hsizeCont
      size_zero_le := by simp
      duhamel_bound := by
        intro tau htau hlocal
        let T : ℝ := a + tau + 1
        have hT : 0 < T := by dsimp [T]; linarith
        have haTerminal : a ≤ a + tau := by linarith
        have hterminalT : a + tau < T := by dsimp [T]; linarith
        have hsol := hglobal T hT
        have hmem : ∀ s ∈ Set.Icc a (a + tau),
            IntervalDomainX2SigmaPerturbation sigma uStar (u s) := by
          intro s hs
          apply intervalDomainMX2SigmaPerturbation_of_classical_positive
            hsol ⟨by linarith [ha, hs.1], by linarith [hs.2, hterminalT]⟩
            hsigma1.le
        have hsmall : ∀ s ∈ Set.Ioo a (a + tau),
            intervalDomainX2SigmaDistance sigma uStar (u s) ≤
              intervalDomainX2SigmaLocalNemytskiiRadiusGeneralM p sigma uStar := by
          intro s hs
          let q : ℝ := s - a
          have hq : q ∈ Set.Icc (0 : ℝ) tau := by
            dsimp [q]
            constructor <;> linarith [hs.1, hs.2]
          have hqBound := hlocal q hq
          simpa [size, q, positivityRadius] using hqBound
        have hduh := paper3StrongDuhamel_restart_actual_local_norm_le_generalM
          hsol ha haTerminal hterminalT heq hgap
          hsigmaStrong hsigma1 hmem hsmall
        let physicalIntegrand : ℝ → ℝ := fun s =>
          C * ((a + tau) - s) ^ (-sigma) *
            Real.exp (-(gap / 2) * ((a + tau) - s)) *
              (K * intervalDomainX2SigmaDistance sigma uStar (u s) ^ 2)
        let shiftedIntegrand : ℝ → ℝ := fun q =>
          (tau - q) ^ (-sigma) *
            Real.exp (-(gap / 2) * (tau - q)) * size q ^ 2
        have hintegralShift :
            (∫ s in a..a + tau, physicalIntegrand s) =
              C * K * (∫ q in (0 : ℝ)..tau, shiftedIntegrand q) := by
          calc
            (∫ s in a..a + tau, physicalIntegrand s) =
                ∫ q in (0 : ℝ)..tau, physicalIntegrand (q + a) := by
              symm
              simpa only [zero_add, add_zero, add_comm] using
                intervalIntegral.integral_comp_add_right
                  (a := (0 : ℝ)) (b := tau) physicalIntegrand a
            _ = ∫ q in (0 : ℝ)..tau, (C * K) * shiftedIntegrand q := by
              refine intervalIntegral.integral_congr (fun q _hq => ?_)
              dsimp [physicalIntegrand, shiftedIntegrand, size]
              rw [show a + tau - (q + a) = tau - q by ring,
                show q + a = a + q by ring]
              ring
            _ = C * K * (∫ q in (0 : ℝ)..tau, shiftedIntegrand q) := by
              rw [intervalIntegral.integral_const_mul]
        change size tau ≤
          1 * Real.exp (-gap * tau) * size 0 +
            C * K * (∫ q in (0 : ℝ)..tau,
              (tau - q) ^ (-sigma) *
                Real.exp (-(gap / 2) * (tau - q)) * size q ^ 2)
        have hduh' : size tau ≤
            Real.exp (-gap * tau) * size 0 +
              ∫ s in a..a + tau, physicalIntegrand s := by
          simpa [size, C, K, physicalIntegrand] using hduh
        rw [hintegralShift] at hduh'
        simpa [shiftedIntegrand] using hduh'
      datum_small := by
        simpa [size] using hrestart
      quadratic_small := by
        simpa [C, K] using hquadratic }
  simpa [size] using H.exponential_bound
