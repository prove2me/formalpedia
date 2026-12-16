-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainSharpSemigroupEstimateData.Lemma_2_1_intervalDomain_sharp
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:55:35.95095+00:00
-- url     : https://prove2.me/submissions/0d0c777e-d7b5-4ba5-b117-fb1c106948ec

import Definitions.hex_ac.hex_88.Def_Chemotaxis_PDE_Interval_NeumannFractionalMultiplierBounds
import Definitions.hex_59.hex_80.Def_Chemotaxis_Paper2_IntervalCosineCoefficientSquareSum
import Definitions.hex_39.hex_f5.Def_Chemotaxis_Paper2_IntervalDomainSharpSemigroupEstimateData
import Definitions.hex_b2.hex_d8.Def_Chemotaxis_Paper2_IntervalPicardIterateRestart
import Mathlib

set_option maxSynthPendingDepth 3

section
noncomputable section
namespace Chemotaxis.PDE.AnalyticSemigroupGen
open Chemotaxis.Paper3
open Chemotaxis.PDE.ResolventEstimate
open scoped ENNReal lp
attribute [-instance] Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma shiftedNeumannEigenvalue_ge_shift (ω : ℝ) (n : ℕ) :
    ω ≤ shiftedNeumannEigenvalue ω n := by
  unfold shiftedNeumannEigenvalue
  have hspec := unitIntervalNeumannSpectrum_eigenvalue_nonneg n
  linarith
end Chemotaxis.PDE.AnalyticSemigroupGen
end
end

section
noncomputable section
namespace Chemotaxis.PDE.NeumannFractionalMultiplier
open Chemotaxis.PDE.AnalyticSemigroupGen
open Chemotaxis.PDE.ResolventEstimate
attribute [-instance] Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Per-coefficient squared fractional smoothing bound:
`‖A^σ e^{-tA} a n‖² ≤ ((σ/e)^σ · t^{-σ})² · ‖a n‖²`.

This is the genuine general-`σ` analogue of
`AnalyticSemigroupGen.shiftedNeumannGeneratorHeatCoeff_sq_le` (the `σ = 1`,
constant `1/t` case); it is the diagonal scalar core of the
`SemigroupEstimateData.fractionalNorm` smoothing estimate. -/
theorem shiftedNeumannFractionalGeneratorHeatCoeff_sq_le
    {ω σ t : ℝ} (hω : 0 ≤ ω) (hσ : 0 ≤ σ) (ht : 0 < t)
    (a : ℕ → ℂ) (n : ℕ) :
    ‖shiftedNeumannFractionalGeneratorHeatCoeff ω σ t a n‖ ^ 2 ≤
      ((σ / Real.exp 1) ^ σ * t ^ (-σ)) ^ 2 * ‖a n‖ ^ 2 := by
  set r := shiftedNeumannEigenvalue ω n with hrdef
  have hr : 0 ≤ r := by
    simpa [hrdef] using shiftedNeumannEigenvalue_nonneg hω n
  -- Scalar multiplier bound at `λ = r`.
  have hcoef : r ^ σ * Real.exp (-(r * t)) ≤ (σ / Real.exp 1) ^ σ * t ^ (-σ) :=
    rpow_mul_exp_neg_mul_le hσ hr ht
  have hcoef_nonneg : 0 ≤ r ^ σ * Real.exp (-(r * t)) :=
    mul_nonneg (Real.rpow_nonneg hr σ) (Real.exp_nonneg _)
  have hC_nonneg : 0 ≤ (σ / Real.exp 1) ^ σ * t ^ (-σ) :=
    mul_nonneg
      (Real.rpow_nonneg (div_nonneg hσ (Real.exp_nonneg 1)) σ)
      (Real.rpow_nonneg ht.le (-σ))
  have hmul :
      r ^ σ * Real.exp (-(r * t)) * ‖a n‖ ≤
        ((σ / Real.exp 1) ^ σ * t ^ (-σ)) * ‖a n‖ :=
    mul_le_mul_of_nonneg_right hcoef (norm_nonneg (a n))
  calc
    ‖shiftedNeumannFractionalGeneratorHeatCoeff ω σ t a n‖ ^ 2
        =
          (‖((r ^ σ : ℝ) : ℂ)‖ *
            (‖(Real.exp (-(r * t)) : ℂ)‖ * ‖a n‖)) ^ 2 := by
          rw [shiftedNeumannFractionalGeneratorHeatCoeff, shiftedNeumannHeatCoeff,
            ← hrdef, norm_mul, norm_mul]
    _ =
          (r ^ σ * Real.exp (-(r * t)) * ‖a n‖) ^ 2 := by
          rw [Complex.norm_of_nonneg (Real.rpow_nonneg hr σ),
            Complex.norm_of_nonneg (Real.exp_nonneg (-(r * t)))]
          ring
    _ ≤ (((σ / Real.exp 1) ^ σ * t ^ (-σ)) * ‖a n‖) ^ 2 := by
          exact
            (sq_le_sq₀
              (mul_nonneg hcoef_nonneg (norm_nonneg _))
              (mul_nonneg hC_nonneg (norm_nonneg _))).mpr hmul
    _ = ((σ / Real.exp 1) ^ σ * t ^ (-σ)) ^ 2 * ‖a n‖ ^ 2 := by ring
end Chemotaxis.PDE.NeumannFractionalMultiplier
end
end

section
noncomputable section
namespace Chemotaxis.PDE.NeumannFractionalSmoothing
open Chemotaxis.PDE.AnalyticSemigroupGen
open Chemotaxis.PDE.ResolventEstimate
open Chemotaxis.PDE.NeumannFractionalMultiplier
attribute [-instance] Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Summability transport: if `‖a n‖²` is summable then so is
`‖A^σ e^{-tA} a n‖²`, by the per-coefficient bound and comparison.

Mirror of `AnalyticSemigroupGen.shiftedNeumannGeneratorHeatCoeff_l2_summable`
with the general-`σ` squared constant `C_σ²` majorant. -/
theorem shiftedNeumannFractionalGeneratorHeatCoeff_l2_summable
    {ω σ t : ℝ} (hω : 0 ≤ ω) (hσ : 0 ≤ σ) (ht : 0 < t)
    {a : ℕ → ℂ} (ha : Summable fun n : ℕ => ‖a n‖ ^ 2) :
    Summable fun n : ℕ =>
      ‖shiftedNeumannFractionalGeneratorHeatCoeff ω σ t a n‖ ^ 2 := by
  apply Summable.of_nonneg_of_le
    (fun n => sq_nonneg _)
    ?_
    (ha.mul_left (((σ / Real.exp 1) ^ σ * t ^ (-σ)) ^ 2))
  intro n
  exact shiftedNeumannFractionalGeneratorHeatCoeff_sq_le hω hσ ht a n
end Chemotaxis.PDE.NeumannFractionalSmoothing
end
end

section
noncomputable section
namespace Chemotaxis.Paper2.IntervalSharpSpectralCalculus
open Chemotaxis.PDE.ResolventEstimate
open Chemotaxis.PDE.AnalyticSemigroupGen
open Chemotaxis.PDE.NeumannFractionalMultiplier
open Chemotaxis.PDE.NeumannFractionalSmoothing
open Chemotaxis.PDE.FractionalPower
attribute [-instance] Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Reusable Parseval lift from a uniform squared multiplier bound to a
coefficient-`L^2` norm bound. -/
theorem coeffL2Norm_le_of_sq_le
    {a b : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (ha : Summable fun n : ℕ => ‖a n‖ ^ 2)
    (hle : ∀ n, ‖b n‖ ^ 2 ≤ C ^ 2 * ‖a n‖ ^ 2) :
    coeffL2Norm b ≤ C * coeffL2Norm a := by
  have hb : Summable fun n : ℕ => ‖b n‖ ^ 2 := by
    apply Summable.of_nonneg_of_le (fun n => sq_nonneg _) hle
      (ha.mul_left (C ^ 2))
  have hmajor : Summable fun n : ℕ => C ^ 2 * ‖a n‖ ^ 2 :=
    ha.mul_left (C ^ 2)
  have htsum := hb.tsum_le_tsum hle hmajor
  have henergy : coeffL2Energy b ≤ C ^ 2 * coeffL2Energy a := by
    simpa [coeffL2Energy, ha.tsum_mul_left] using htsum
  have hsqrt := Real.sqrt_le_sqrt henergy
  calc
    coeffL2Norm b = Real.sqrt (coeffL2Energy b) := rfl
    _ ≤ Real.sqrt (C ^ 2 * coeffL2Energy a) := hsqrt
    _ = C * coeffL2Norm a := by
      rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]
      rfl
attribute [-instance] Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Comparison of two positive shifted Neumann eigenvalues. -/
theorem shiftedNeumannEigenvalue_le_max_ratio_mul
    {alpha beta : ℝ} (halpha : 0 < alpha) (hbeta : 0 < beta) (n : ℕ) :
    shiftedNeumannEigenvalue alpha n ≤
      max 1 (alpha / beta) * shiftedNeumannEigenvalue beta n := by
  let K : ℝ := max 1 (alpha / beta)
  let lam : ℝ := Chemotaxis.Paper3.unitIntervalNeumannSpectrum.eigenvalue n
  have hlam : 0 ≤ lam := unitIntervalNeumannSpectrum_eigenvalue_nonneg n
  have hK_one : 1 ≤ K := le_max_left 1 (alpha / beta)
  have hK_ratio : alpha / beta ≤ K := le_max_right 1 (alpha / beta)
  have halpha_le : alpha ≤ K * beta := by
    have hmul := mul_le_mul_of_nonneg_right hK_ratio hbeta.le
    calc
      alpha = (alpha / beta) * beta := by
        field_simp [ne_of_gt hbeta]
      _ ≤ K * beta := hmul
  have hlam_le : lam ≤ K * lam := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right hK_one hlam
  unfold shiftedNeumannEigenvalue
  change lam + alpha ≤ K * (lam + beta)
  calc
    lam + alpha ≤ K * lam + K * beta := add_le_add hlam_le halpha_le
    _ = K * (lam + beta) := by ring
attribute [-instance] Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Per-mode comparison of two positive shifted fractional weights. -/
theorem shiftedSpectralFractionalCoeff_sq_le_of_pos
    {alpha beta sigma : ℝ} (halpha : 0 < alpha) (hbeta : 0 < beta)
    (hsigma : 0 ≤ sigma) (a : ℕ → ℂ) (n : ℕ) :
    ‖shiftedSpectralFractionalCoeff alpha sigma a n‖ ^ 2 ≤
      (max 1 (alpha / beta) ^ sigma) ^ 2 *
        ‖shiftedSpectralFractionalCoeff beta sigma a n‖ ^ 2 := by
  let K : ℝ := max 1 (alpha / beta)
  let ra := shiftedNeumannEigenvalue alpha n
  let rb := shiftedNeumannEigenvalue beta n
  have hra : 0 ≤ ra := shiftedNeumannEigenvalue_nonneg halpha.le n
  have hrb : 0 ≤ rb := shiftedNeumannEigenvalue_nonneg hbeta.le n
  have hK : 0 ≤ K := (le_max_left 1 (alpha / beta)).trans' zero_le_one
  have hrle : ra ≤ K * rb := by
    simpa [ra, rb, K] using
      shiftedNeumannEigenvalue_le_max_ratio_mul halpha hbeta n
  have hpow : ra ^ sigma ≤ K ^ sigma * rb ^ sigma := by
    calc
      ra ^ sigma ≤ (K * rb) ^ sigma :=
        Real.rpow_le_rpow hra hrle hsigma
      _ = K ^ sigma * rb ^ sigma := Real.mul_rpow hK hrb
  have hleft : 0 ≤ ra ^ sigma := Real.rpow_nonneg hra sigma
  have hright : 0 ≤ K ^ sigma * rb ^ sigma :=
    mul_nonneg (Real.rpow_nonneg hK sigma) (Real.rpow_nonneg hrb sigma)
  have hmul : ra ^ sigma * ‖a n‖ ≤
      (K ^ sigma * rb ^ sigma) * ‖a n‖ :=
    mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
  calc
    ‖shiftedSpectralFractionalCoeff alpha sigma a n‖ ^ 2 =
        (ra ^ sigma * ‖a n‖) ^ 2 := by
      rw [shiftedSpectralFractionalCoeff, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hleft]
    _ ≤ ((K ^ sigma * rb ^ sigma) * ‖a n‖) ^ 2 :=
      (sq_le_sq₀
        (mul_nonneg hleft (norm_nonneg _))
        (mul_nonneg hright (norm_nonneg _))).mpr hmul
    _ = (K ^ sigma) ^ 2 *
        ‖shiftedSpectralFractionalCoeff beta sigma a n‖ ^ 2 := by
      rw [shiftedSpectralFractionalCoeff, norm_mul, Complex.norm_real,
        Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hrb sigma)]
      ring
    _ = (max 1 (alpha / beta) ^ sigma) ^ 2 *
        ‖shiftedSpectralFractionalCoeff beta sigma a n‖ ^ 2 := rfl
attribute [-instance] Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Fractional-domain membership transports between any two positive shifts. -/
theorem shiftedSpectralFractionalCoeff_l2_summable_of_pos
    {alpha beta sigma : ℝ} (halpha : 0 < alpha) (hbeta : 0 < beta)
    (hsigma : 0 ≤ sigma) {a : ℕ → ℂ}
    (hbetaSum : Summable fun n : ℕ =>
      ‖shiftedSpectralFractionalCoeff beta sigma a n‖ ^ 2) :
    Summable fun n : ℕ =>
      ‖shiftedSpectralFractionalCoeff alpha sigma a n‖ ^ 2 := by
  apply Summable.of_nonneg_of_le
    (fun n => sq_nonneg _)
    (shiftedSpectralFractionalCoeff_sq_le_of_pos
      halpha hbeta hsigma a)
    (hbetaSum.mul_left ((max 1 (alpha / beta) ^ sigma) ^ 2))
attribute [-instance] Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Norm comparison for positive shifted fractional graph norms. -/
theorem shiftedSpectralFractionalNorm_le_of_pos
    {alpha beta sigma : ℝ} (halpha : 0 < alpha) (hbeta : 0 < beta)
    (hsigma : 0 ≤ sigma) {a : ℕ → ℂ}
    (hbetaSum : Summable fun n : ℕ =>
      ‖shiftedSpectralFractionalCoeff beta sigma a n‖ ^ 2) :
    shiftedSpectralFractionalNorm alpha sigma a ≤
      max 1 (alpha / beta) ^ sigma *
        shiftedSpectralFractionalNorm beta sigma a := by
  apply coeffL2Norm_le_of_sq_le
  · exact Real.rpow_nonneg
      (le_trans zero_le_one (le_max_left 1 (alpha / beta))) sigma
  · exact hbetaSum
  · exact shiftedSpectralFractionalCoeff_sq_le_of_pos
      halpha hbeta hsigma a
attribute [-instance] Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Scalar time-splitting estimate.  The spectral gap `omega` supplies the
`exp (-delta*t)` factor for every `0 < delta < omega`; the remaining fraction
of time supplies `t^{-sigma}` smoothing. -/
theorem rpow_mul_exp_neg_mul_le_with_decay
    {omega delta sigma r t : ℝ} (homega : 0 < omega)
    (hdelta : 0 < delta) (hdeltaomega : delta < omega)
    (hsigma : 0 ≤ sigma) (hr : 0 ≤ r) (homegar : omega ≤ r)
    (ht : 0 < t) :
    r ^ sigma * Real.exp (-(r * t)) ≤
      ((sigma / Real.exp 1) ^ sigma *
          (1 - delta / omega) ^ (-sigma)) *
        t ^ (-sigma) * Real.exp (-(delta * t)) := by
  let theta : ℝ := delta / omega
  let c : ℝ := 1 - theta
  have htheta_pos : 0 < theta := div_pos hdelta homega
  have htheta_lt_one : theta < 1 := (div_lt_one homega).2 hdeltaomega
  have hc_pos : 0 < c := by
    dsimp [c]
    linarith
  have hfirst :=
    rpow_mul_exp_neg_mul_le hsigma hr (mul_pos hc_pos ht)
  have homega_theta : omega * theta = delta := by
    dsimp [theta]
    field_simp [ne_of_gt homega]
  have hdelta_le_rtheta : delta ≤ r * theta := by
    rw [← homega_theta]
    exact mul_le_mul_of_nonneg_right homegar htheta_pos.le
  have hdelta_t_le : delta * t ≤ r * (theta * t) := by
    calc
      delta * t ≤ (r * theta) * t :=
        mul_le_mul_of_nonneg_right hdelta_le_rtheta ht.le
      _ = r * (theta * t) := by ring
  have hsecond :
      Real.exp (-(r * (theta * t))) ≤ Real.exp (-(delta * t)) :=
    Real.exp_le_exp.mpr (neg_le_neg hdelta_t_le)
  have hfirst_nonneg :
      0 ≤ (sigma / Real.exp 1) ^ sigma * (c * t) ^ (-sigma) :=
    mul_nonneg
      (Real.rpow_nonneg (div_nonneg hsigma (Real.exp_nonneg 1)) sigma)
      (Real.rpow_nonneg (mul_pos hc_pos ht).le (-sigma))
  calc
    r ^ sigma * Real.exp (-(r * t)) =
        (r ^ sigma * Real.exp (-(r * (c * t)))) *
          Real.exp (-(r * (theta * t))) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      dsimp [c, theta]
      ring
    _ ≤ ((sigma / Real.exp 1) ^ sigma * (c * t) ^ (-sigma)) *
          Real.exp (-(r * (theta * t))) :=
      mul_le_mul_of_nonneg_right hfirst (Real.exp_nonneg _)
    _ ≤ ((sigma / Real.exp 1) ^ sigma * (c * t) ^ (-sigma)) *
          Real.exp (-(delta * t)) :=
      mul_le_mul_of_nonneg_left hsecond hfirst_nonneg
    _ = ((sigma / Real.exp 1) ^ sigma *
          (1 - delta / omega) ^ (-sigma)) *
        t ^ (-sigma) * Real.exp (-(delta * t)) := by
      rw [Real.mul_rpow hc_pos.le ht.le]
      dsimp [c, theta]
      ring
attribute [-instance] Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Per-mode squared form of exponentially damped fractional smoothing. -/
theorem shiftedSpectralFractionalHeatCoeff_sq_le_with_decay
    {omega delta sigma t : ℝ} (homega : 0 < omega)
    (hdelta : 0 < delta) (hdeltaomega : delta < omega)
    (hsigma : 0 ≤ sigma) (ht : 0 < t)
    (a : ℕ → ℂ) (n : ℕ) :
    ‖shiftedSpectralFractionalCoeff omega sigma
        (shiftedNeumannHeatCoeff omega t a) n‖ ^ 2 ≤
      ((((sigma / Real.exp 1) ^ sigma *
          (1 - delta / omega) ^ (-sigma)) *
        t ^ (-sigma) * Real.exp (-(delta * t))) ^ 2) * ‖a n‖ ^ 2 := by
  let r := shiftedNeumannEigenvalue omega n
  let C := ((sigma / Real.exp 1) ^ sigma *
      (1 - delta / omega) ^ (-sigma)) *
    t ^ (-sigma) * Real.exp (-(delta * t))
  have hr : 0 ≤ r :=
    shiftedNeumannEigenvalue_nonneg homega.le n
  have homegar : omega ≤ r :=
    shiftedNeumannEigenvalue_ge_shift omega n
  have hcoef : r ^ sigma * Real.exp (-(r * t)) ≤ C := by
    simpa [C] using
      rpow_mul_exp_neg_mul_le_with_decay homega hdelta hdeltaomega
        hsigma hr homegar ht
  have hcoef_nonneg : 0 ≤ r ^ sigma * Real.exp (-(r * t)) :=
    mul_nonneg (Real.rpow_nonneg hr sigma) (Real.exp_nonneg _)
  have hcbase : 0 < 1 - delta / omega := by
    have : delta / omega < 1 := (div_lt_one homega).2 hdeltaomega
    linarith
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    positivity
  have hmul :
      r ^ sigma * Real.exp (-(r * t)) * ‖a n‖ ≤ C * ‖a n‖ :=
    mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
  calc
    ‖shiftedSpectralFractionalCoeff omega sigma
        (shiftedNeumannHeatCoeff omega t a) n‖ ^ 2 =
        (r ^ sigma * Real.exp (-(r * t)) * ‖a n‖) ^ 2 := by
      rw [shiftedSpectralFractionalCoeff, shiftedNeumannHeatCoeff,
        norm_mul, norm_mul]
      change
        (‖((r ^ sigma : ℝ) : ℂ)‖ *
          (‖((Real.exp (-(r * t)) : ℝ) : ℂ)‖ * ‖a n‖)) ^ 2 = _
      rw [Complex.norm_of_nonneg (Real.rpow_nonneg hr sigma),
        Complex.norm_of_nonneg (Real.exp_nonneg _)]
      ring
    _ ≤ (C * ‖a n‖) ^ 2 :=
      (sq_le_sq₀
        (mul_nonneg hcoef_nonneg (norm_nonneg _))
        (mul_nonneg hC_nonneg (norm_nonneg _))).mpr hmul
    _ = C ^ 2 * ‖a n‖ ^ 2 := by ring
    _ = ((((sigma / Real.exp 1) ^ sigma *
          (1 - delta / omega) ^ (-sigma)) *
        t ^ (-sigma) * Real.exp (-(delta * t))) ^ 2) * ‖a n‖ ^ 2 := rfl
attribute [-instance] Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Lemma-2.1 smoothing shape, at the honest coefficient-`L^2` level, with
the shift `omega` providing the requested exponential decay. -/
theorem shiftedSpectralFractionalNorm_heat_le_with_decay
    {omega delta sigma t : ℝ} (homega : 0 < omega)
    (hdelta : 0 < delta) (hdeltaomega : delta < omega)
    (hsigma : 0 ≤ sigma) (ht : 0 < t)
    {a : ℕ → ℂ} (ha : Summable fun n : ℕ => ‖a n‖ ^ 2) :
    shiftedSpectralFractionalNorm omega sigma
        (shiftedNeumannHeatCoeff omega t a) ≤
      ((sigma / Real.exp 1) ^ sigma *
          (1 - delta / omega) ^ (-sigma)) *
        t ^ (-sigma) * Real.exp (-(delta * t)) * coeffL2Norm a := by
  apply coeffL2Norm_le_of_sq_le
  · have hcbase : 0 < 1 - delta / omega := by
      have : delta / omega < 1 := (div_lt_one homega).2 hdeltaomega
      linarith
    positivity
  · exact ha
  · exact shiftedSpectralFractionalHeatCoeff_sq_le_with_decay
      homega hdelta hdeltaomega hsigma ht a
attribute [-instance] Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Existential-constant packaging matching the first branch of Lemma 2.1. -/
theorem shiftedSpectralFractionalNorm_heat_decay_exists
    {omega delta sigma : ℝ} (homega : 0 < omega)
    (hdelta : 0 < delta) (hdeltaomega : delta < omega)
    (hsigma : 0 ≤ sigma) :
    ∃ C > 0, ∀ t > 0, ∀ a : ℕ → ℂ,
      Summable (fun n : ℕ => ‖a n‖ ^ 2) →
      shiftedSpectralFractionalNorm omega sigma
          (shiftedNeumannHeatCoeff omega t a) ≤
        C * t ^ (-sigma) * Real.exp (-(delta * t)) * coeffL2Norm a := by
  let c : ℝ := 1 - delta / omega
  let C : ℝ := (sigma / Real.exp 1) ^ sigma * c ^ (-sigma)
  have hc : 0 < c := by
    dsimp [c]
    have : delta / omega < 1 := (div_lt_one homega).2 hdeltaomega
    linarith
  have hC : 0 < C := by
    dsimp [C]
    rcases eq_or_lt_of_le hsigma with hzero | hpos
    · subst sigma
      norm_num
    · exact mul_pos
        (Real.rpow_pos_of_pos (div_pos hpos (Real.exp_pos 1)) _)
        (Real.rpow_pos_of_pos hc _)
  refine ⟨C, hC, ?_⟩
  intro t ht a ha
  simpa [C, c, mul_assoc] using
    shiftedSpectralFractionalNorm_heat_le_with_decay
      homega hdelta hdeltaomega hsigma ht ha
attribute [-instance] Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Lemma-2.1 smoothing with the fixed graph norm
`(1 - Delta_N)^sigma` and the independently shifted heat generator
`omega - Delta_N`.  This is the exact shift convention needed when
`omega = p.mu`. -/
theorem shiftOneSpectralFractionalNorm_heat_decay_exists
    {omega delta sigma : ℝ} (homega : 0 < omega)
    (hdelta : 0 < delta) (hdeltaomega : delta < omega)
    (hsigma : 0 ≤ sigma) :
    ∃ C > 0, ∀ t > 0, ∀ a : ℕ → ℂ,
      Summable (fun n : ℕ => ‖a n‖ ^ 2) →
      shiftedSpectralFractionalNorm 1 sigma
          (shiftedNeumannHeatCoeff omega t a) ≤
        C * t ^ (-sigma) * Real.exp (-(delta * t)) * coeffL2Norm a := by
  rcases shiftedSpectralFractionalNorm_heat_decay_exists
      homega hdelta hdeltaomega hsigma with ⟨C0, hC0, hbase⟩
  let K : ℝ := max 1 (1 / omega)
  let C : ℝ := K ^ sigma * C0
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left 1 (1 / omega))
  have hKpow : 0 < K ^ sigma := Real.rpow_pos_of_pos hK sigma
  have hC : 0 < C := mul_pos hKpow hC0
  refine ⟨C, hC, ?_⟩
  intro t ht a ha
  have hweighted : Summable fun n : ℕ =>
      ‖shiftedSpectralFractionalCoeff omega sigma
        (shiftedNeumannHeatCoeff omega t a) n‖ ^ 2 := by
    simpa [shiftedSpectralFractionalCoeff,
      shiftedNeumannFractionalGeneratorHeatCoeff] using
      shiftedNeumannFractionalGeneratorHeatCoeff_l2_summable
        homega.le hsigma ht ha
  have hcompare := shiftedSpectralFractionalNorm_le_of_pos
    (alpha := (1 : ℝ)) (beta := omega) (sigma := sigma)
    (by norm_num) homega hsigma hweighted
  have hsmooth := hbase t ht a ha
  calc
    shiftedSpectralFractionalNorm 1 sigma
        (shiftedNeumannHeatCoeff omega t a) ≤
      K ^ sigma * shiftedSpectralFractionalNorm omega sigma
        (shiftedNeumannHeatCoeff omega t a) := by
          simpa [K] using hcompare
    _ ≤ K ^ sigma *
        (C0 * t ^ (-sigma) * Real.exp (-(delta * t)) * coeffL2Norm a) :=
      mul_le_mul_of_nonneg_left hsmooth hKpow.le
    _ = C * t ^ (-sigma) * Real.exp (-(delta * t)) * coeffL2Norm a := by
      dsimp [C]
      ring
attribute [-instance] Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Per-mode sharp difference estimate
`|(exp (-t r) - 1)a_n| <= t^sigma |r^sigma a_n|`. -/
theorem shiftedNeumannHeatDifferenceCoeff_sq_le
    {omega t sigma : ℝ} (homega : 0 ≤ omega) (ht : 0 < t)
    (hsigma : 0 < sigma) (hsigma_one : sigma ≤ 1)
    (a : ℕ → ℂ) (n : ℕ) :
    ‖shiftedNeumannHeatDifferenceCoeff omega t a n‖ ^ 2 ≤
      (t ^ sigma) ^ 2 *
        ‖shiftedSpectralFractionalCoeff omega sigma a n‖ ^ 2 := by
  let r := shiftedNeumannEigenvalue omega n
  have hr : 0 ≤ r := shiftedNeumannEigenvalue_nonneg homega n
  have h :=
    Chemotaxis.Paper2.IntervalDomainLemma21.spectralCoeff_heat_difference_sq_le
      (lambda := r) (t := t) (sigma := sigma) (a := a n)
      hr ht hsigma hsigma_one
  calc
    ‖shiftedNeumannHeatDifferenceCoeff omega t a n‖ ^ 2 =
        ‖(((Real.exp (-(t * r)) - 1 : ℝ) : ℂ) * a n)‖ ^ 2 := by
      unfold shiftedNeumannHeatDifferenceCoeff shiftedNeumannHeatCoeff
      change ‖(Real.exp (-(r * t)) : ℂ) * a n - a n‖ ^ 2 = _
      congr 2
      have hexp : Real.exp (-(r * t)) = Real.exp (-(t * r)) := by
        congr 1
        ring
      rw [hexp]
      push_cast
      ring
    _ ≤ ((t ^ sigma * r ^ sigma) ^ 2) * ‖a n‖ ^ 2 := h
    _ = (t ^ sigma) ^ 2 *
        ‖shiftedSpectralFractionalCoeff omega sigma a n‖ ^ 2 := by
      rw [shiftedSpectralFractionalCoeff, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hr sigma)]
      ring
attribute [-instance] Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Sharp `S(t)-I` estimate in the genuine shifted fractional domain. -/
theorem shiftedNeumannHeatDifferenceCoeff_l2_norm_le
    {omega t sigma : ℝ} (homega : 0 ≤ omega) (ht : 0 < t)
    (hsigma : 0 < sigma) (hsigma_one : sigma ≤ 1)
    {a : ℕ → ℂ}
    (hfrac : Summable fun n : ℕ =>
      ‖shiftedSpectralFractionalCoeff omega sigma a n‖ ^ 2) :
    coeffL2Norm (shiftedNeumannHeatDifferenceCoeff omega t a) ≤
      t ^ sigma * shiftedSpectralFractionalNorm omega sigma a := by
  exact coeffL2Norm_le_of_sq_le
    (Real.rpow_nonneg ht.le sigma) hfrac
    (shiftedNeumannHeatDifferenceCoeff_sq_le
      homega ht hsigma hsigma_one a)
attribute [-instance] Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Lemma-2.1 difference estimate for the shifted heat generator, measured
against the fixed shift-one fractional graph norm. -/
theorem shiftedNeumannHeatDifferenceCoeff_shiftOneNorm_exists
    {omega sigma : ℝ} (homega : 0 < omega)
    (hsigma : 0 < sigma) (hsigma_one : sigma ≤ 1) :
    ∃ C > 0, ∀ t > 0, ∀ a : ℕ → ℂ,
      Summable (fun n : ℕ =>
        ‖shiftedSpectralFractionalCoeff 1 sigma a n‖ ^ 2) →
      coeffL2Norm (shiftedNeumannHeatDifferenceCoeff omega t a) ≤
        C * t ^ sigma * shiftedSpectralFractionalNorm 1 sigma a := by
  let C : ℝ := max 1 (omega / 1) ^ sigma
  have hK : 0 < max 1 (omega / 1) :=
    lt_of_lt_of_le zero_lt_one (le_max_left 1 (omega / 1))
  have hC : 0 < C := Real.rpow_pos_of_pos hK sigma
  refine ⟨C, hC, ?_⟩
  intro t ht a hfracOne
  have hfracOmega : Summable fun n : ℕ =>
      ‖shiftedSpectralFractionalCoeff omega sigma a n‖ ^ 2 :=
    shiftedSpectralFractionalCoeff_l2_summable_of_pos
      homega (by norm_num) hsigma.le hfracOne
  have hdiff := shiftedNeumannHeatDifferenceCoeff_l2_norm_le
    homega.le ht hsigma hsigma_one hfracOmega
  have hcompare := shiftedSpectralFractionalNorm_le_of_pos
    (alpha := omega) (beta := (1 : ℝ)) (sigma := sigma)
    homega (by norm_num) hsigma.le hfracOne
  have htfrac : 0 ≤ t ^ sigma := Real.rpow_nonneg ht.le sigma
  calc
    coeffL2Norm (shiftedNeumannHeatDifferenceCoeff omega t a) ≤
        t ^ sigma * shiftedSpectralFractionalNorm omega sigma a := hdiff
    _ ≤ t ^ sigma *
        (max 1 (omega / 1) ^ sigma *
          shiftedSpectralFractionalNorm 1 sigma a) :=
      mul_le_mul_of_nonneg_left hcompare htfrac
    _ = C * t ^ sigma * shiftedSpectralFractionalNorm 1 sigma a := by
      dsimp [C]
      ring
end Chemotaxis.Paper2.IntervalSharpSpectralCalculus
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainSharpSemigroupEstimateData
open Chemotaxis.IntervalDomain
open Chemotaxis.HeatKernelGradientEstimates
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.CosineSpectrum
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.PDE.AnalyticSemigroupGen
open Chemotaxis.PDE.ResolventEstimate
open Chemotaxis.Paper2.IntervalDomainLemma21
open Chemotaxis.Paper2.IntervalSharpSpectralCalculus
open Chemotaxis.Paper2.IntervalSharpSpectralHolderEmbedding
open Chemotaxis.Paper2.IntervalSharpSpectralPhysicalFractionalDivergenceL2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
@[simp] theorem intervalDomainSharpSemigroupEstimateData_lpNorm_two
    (omega : ℝ) (u : intervalDomain.Point → ℝ) :
    (intervalDomainSharpSemigroupEstimateData omega).lpNorm 2 u =
      coeffL2Norm (intervalDomainSharpCoeff u) := by
  simp [intervalDomainSharpSemigroupEstimateData]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
@[simp] theorem intervalDomainSharpSemigroupEstimateData_fractionalNorm_two
    (omega sigma : ℝ) (u : intervalDomain.Point → ℝ) :
    (intervalDomainSharpSemigroupEstimateData omega).fractionalNorm sigma 2 u =
      shiftedSpectralFractionalNorm 1 sigma
        (intervalDomainSharpCoeff u) := by
  simp [intervalDomainSharpSemigroupEstimateData,
    intervalDomainShiftOneFractionalNorm]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
@[simp] theorem intervalDomainSharpSemigroupEstimateData_embeddingNorm_two
    (omega theta sigma : ℝ) (u : intervalDomain.Point → ℝ) :
    (intervalDomainSharpSemigroupEstimateData omega).embeddingNorm
        theta 2 sigma u =
      ∑' n : ℕ, holderCoeffNorm theta (intervalDomainSharpCoeff u) n := by
  simp [intervalDomainSharpSemigroupEstimateData,
    intervalDomainSpectralHolderNorm]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Cosine coefficients only see the open physical interval. -/
theorem cosineCoeffs_congr_on_unitIntervalInterior
    {f g : ℝ → ℝ}
    (hfg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, f x = g x) (k : ℕ) :
    cosineCoeffs f k = cosineCoeffs g k := by
  rw [Chemotaxis.IntervalMildPicardRegularity.cosineCoeffs_eq_factor_mul_integral,
    Chemotaxis.IntervalMildPicardRegularity.cosineCoeffs_eq_factor_mul_integral]
  congr 1
  apply intervalIntegral.integral_congr_ae
  rw [MeasureTheory.ae_iff]
  apply MeasureTheory.measure_mono_null
      (t := ({(1 : ℝ)} : Set ℝ)) ?_ (by simp)
  intro x hx
  simp only [Set.mem_ofPred_eq, not_forall] at hx
  obtain ⟨hmem, hfail⟩ := hx
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1), Set.mem_Ioc] at hmem
  simp only [Set.mem_singleton_iff]
  by_contra hx1
  exact hfail (by rw [hfg x ⟨hmem.1, lt_of_le_of_ne hmem.2 hx1⟩])
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The interval carrier has exactly its prescribed real cosine
coefficients whenever they are absolutely summable. -/
theorem intervalDomainSharpRealCoeff_cosineCarrier
    {c : ℕ → ℝ} (hc : Summable fun n : ℕ => |c n|) (k : ℕ) :
    intervalDomainSharpRealCoeff (intervalDomainCosineCarrier c) k = c k := by
  unfold intervalDomainSharpRealCoeff
  rw [cosineCoeffs_congr_on_unitIntervalInterior
    (g := fun x : ℝ => ∑' n : ℕ, c n * cosineMode n x) (k := k)]
  · exact
      Chemotaxis.IntervalPicardIterateRestart.cosineCoeffs_of_l1_cosineSeries
        hc k
  · intro x hx
    simp [intervalDomainLift, intervalDomainCosineCarrier,
      intervalDomainCosineCarrierValue, hx.1.le, hx.2.le]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Absolute coefficient summability makes the ambient carrier continuous. -/
theorem intervalDomainCosineCarrierValue_continuous
    {c : ℕ → ℝ} (hc : Summable fun n : ℕ => |c n|) :
    Continuous (intervalDomainCosineCarrierValue c) := by
  unfold intervalDomainCosineCarrierValue
  exact continuous_tsum
    (fun n => by
      change Continuous fun x : ℝ =>
        c n * Real.cos ((n : ℝ) * Real.pi * x)
      fun_prop)
    hc
    (fun n x => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left
        (Real.abs_cos_le_one ((n : ℝ) * Real.pi * x))
        (abs_nonneg (c n))).trans_eq (mul_one _))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Subtractivity of cosine coefficients under the minimal interval
integrability hypotheses. -/
theorem cosineCoeffs_sub_of_intervalIntegrable
    {f g : ℝ → ℝ} (k : ℕ)
    (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) :
    cosineCoeffs (fun x => f x - g x) k =
      cosineCoeffs f k - cosineCoeffs g k := by
  rw [Chemotaxis.IntervalMildPicardRegularity.cosineCoeffs_eq_factor_mul_integral,
    Chemotaxis.IntervalMildPicardRegularity.cosineCoeffs_eq_factor_mul_integral,
    Chemotaxis.IntervalMildPicardRegularity.cosineCoeffs_eq_factor_mul_integral]
  let w : ℝ → ℝ := fun x => Real.cos ((k : ℝ) * Real.pi * x)
  have hw : ContinuousOn w (Set.uIcc (0 : ℝ) 1) := by
    exact (Real.continuous_cos.comp (by fun_prop)).continuousOn
  have hfw : IntervalIntegrable (fun x => w x * f x) volume 0 1 :=
    hf.continuousOn_mul hw
  have hgw : IntervalIntegrable (fun x => w x * g x) volume 0 1 :=
    hg.continuousOn_mul hw
  have hsplit :
      (∫ x in (0 : ℝ)..1, w x * (f x - g x)) =
        (∫ x in (0 : ℝ)..1, w x * f x) -
          ∫ x in (0 : ℝ)..1, w x * g x := by
    rw [← intervalIntegral.integral_sub hfw hgw]
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    ring
  rw [hsplit]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- A physical `MemLp 2` input is interval-integrable. -/
theorem intervalDomainLift_intervalIntegrable_of_memLp_two
    {u : intervalDomain.Point → ℝ}
    (hu : MemLp (intervalDomainLift u) 2 (intervalMeasure 1)) :
    IntervalIntegrable (intervalDomainLift u) volume 0 1 := by
  have huL1 : Integrable (intervalDomainLift u) (intervalMeasure 1) :=
    memLp_one_iff_integrable.mp (hu.mono_exponent (by norm_num))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le
    (by norm_num : (0 : ℝ) ≤ 1)]
  have huIcc : IntegrableOn (intervalDomainLift u)
      (Set.Icc (0 : ℝ) 1) volume := huL1
  exact huIcc.mono_set Set.Ioc_subset_Icc_self
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- `MemLp 2` supplies the coefficient-domain hypothesis used below. -/
theorem intervalDomainSharpCoeffL2_of_memLp
    {u : intervalDomain.Point → ℝ}
    (hu : MemLp (intervalDomainLift u) 2 (intervalMeasure 1)) :
    IntervalDomainSharpCoeffL2 u := by
  rcases Chemotaxis.CosineCoefficientSquareSum.cosineCoeffs_l2_of_memLp hu with
    ⟨hsum, _hbound⟩
  simpa [IntervalDomainSharpCoeffL2, intervalDomainSharpCoeff,
    intervalDomainSharpRealCoeff, Complex.norm_real, Real.norm_eq_abs,
    sq_abs] using hsum
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Positive shifted heat damping makes the carrier coefficients absolutely
summable from `L²` coefficient data. -/
theorem intervalDomainSharpHeatCoeff_abs_summable
    {omega t : ℝ} (_homega : 0 < omega) (ht : 0 < t)
    {u : intervalDomain.Point → ℝ} (hu : IntervalDomainSharpCoeffL2 u) :
    Summable fun n : ℕ => |intervalDomainSharpHeatCoeff omega t u n| := by
  have htrace :=
    unitIntervalCosineHeatTrace_single_exp_summable (t := 2 * t) (by linarith)
  have hmultSq : Summable fun n : ℕ =>
      (Real.exp (-(shiftedNeumannEigenvalue omega n * t))) ^ 2 := by
    refine (htrace.mul_left (Real.exp (-(2 * omega * t)))).congr ?_
    intro n
    calc
      Real.exp (-(2 * omega * t)) *
          Real.exp (-(2 * t) * unitIntervalCosineEigenvalue n) =
        Real.exp (-(2 * omega * t) +
          -(2 * t) * unitIntervalCosineEigenvalue n) := by
            rw [Real.exp_add]
      _ = Real.exp
          (-((shiftedNeumannEigenvalue omega n) * t) +
            -((shiftedNeumannEigenvalue omega n) * t)) := by
        congr 1
        unfold shiftedNeumannEigenvalue unitIntervalCosineEigenvalue
          Chemotaxis.Paper3.unitIntervalNeumannSpectrum
        ring
      _ = Real.exp (-(shiftedNeumannEigenvalue omega n * t)) *
          Real.exp (-(shiftedNeumannEigenvalue omega n * t)) := by
        rw [Real.exp_add]
      _ = (Real.exp (-(shiftedNeumannEigenvalue omega n * t))) ^ 2 := by
        ring
  have huReal : Summable fun n : ℕ =>
      (intervalDomainSharpRealCoeff u n) ^ 2 := by
    simpa [IntervalDomainSharpCoeffL2, intervalDomainSharpCoeff,
      Complex.norm_real, Real.norm_eq_abs, sq_abs] using hu
  have hproduct := real_summable_abs_mul_of_summable_sq hmultSq huReal
  exact hproduct.congr fun n => by
    simp only [intervalDomainSharpHeatCoeff]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Exact complex coefficient identity for the heat carrier. -/
theorem intervalDomainSharpCoeff_heatSemigroup
    {omega t : ℝ} (homega : 0 < omega) (ht : 0 < t)
    {u : intervalDomain.Point → ℝ} (hu : IntervalDomainSharpCoeffL2 u) :
    intervalDomainSharpCoeff
        (intervalDomainSharpHeatSemigroup omega t u) =
      shiftedNeumannHeatCoeff omega t (intervalDomainSharpCoeff u) := by
  funext n
  have hreal := intervalDomainSharpRealCoeff_cosineCarrier
    (intervalDomainSharpHeatCoeff_abs_summable homega ht hu) n
  change
    ((intervalDomainSharpRealCoeff
      (intervalDomainCosineCarrier
        (intervalDomainSharpHeatCoeff omega t u)) n : ℝ) : ℂ) = _
  rw [hreal]
  simp [intervalDomainSharpHeatCoeff, shiftedNeumannHeatCoeff,
    intervalDomainSharpCoeff, intervalDomainSharpRealCoeff]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Exact coefficient identity for the physical pointwise heat difference.
Unlike the raw statement-layer interface, this bridge explicitly asks that
the input be in physical `L²`. -/
theorem intervalDomainSharpCoeff_heatSemigroup_sub
    {omega t : ℝ} (homega : 0 < omega) (ht : 0 < t)
    {u : intervalDomain.Point → ℝ}
    (huMem : MemLp (intervalDomainLift u) 2 (intervalMeasure 1)) :
    intervalDomainSharpCoeff
        (fun x => intervalDomainSharpHeatSemigroup omega t u x - u x) =
      shiftedNeumannHeatDifferenceCoeff omega t
        (intervalDomainSharpCoeff u) := by
  have huCoeff : IntervalDomainSharpCoeffL2 u :=
    intervalDomainSharpCoeffL2_of_memLp huMem
  have hsum := intervalDomainSharpHeatCoeff_abs_summable
    homega ht huCoeff
  let G : ℝ → ℝ :=
    intervalDomainCosineCarrierValue (intervalDomainSharpHeatCoeff omega t u)
  have hGcont : Continuous G := by
    exact intervalDomainCosineCarrierValue_continuous hsum
  have hGint : IntervalIntegrable G volume 0 1 :=
    hGcont.intervalIntegrable 0 1
  have huInt : IntervalIntegrable (intervalDomainLift u) volume 0 1 :=
    intervalDomainLift_intervalIntegrable_of_memLp_two huMem
  funext n
  have hcongr :
      cosineCoeffs
          (intervalDomainLift
            (fun x => intervalDomainSharpHeatSemigroup omega t u x - u x)) n =
        cosineCoeffs (fun x => G x - intervalDomainLift u x) n := by
    apply cosineCoeffs_congr_on_unitIntervalInterior
    intro x hx
    simp [intervalDomainLift, intervalDomainSharpHeatSemigroup,
      intervalDomainCosineCarrier, G, hx.1.le, hx.2.le]
  have hGcoeff :
      cosineCoeffs G n = intervalDomainSharpHeatCoeff omega t u n := by
    exact
      Chemotaxis.IntervalPicardIterateRestart.cosineCoeffs_of_l1_cosineSeries
        hsum n
  change
    ((cosineCoeffs
      (intervalDomainLift
        (fun x => intervalDomainSharpHeatSemigroup omega t u x - u x)) n : ℝ) : ℂ) = _
  rw [hcongr, cosineCoeffs_sub_of_intervalIntegrable n hGint huInt, hGcoeff]
  simp [intervalDomainSharpHeatCoeff, shiftedNeumannHeatDifferenceCoeff,
    shiftedNeumannHeatCoeff, intervalDomainSharpCoeff,
    intervalDomainSharpRealCoeff]
end Chemotaxis.Paper2.IntervalDomainSharpSemigroupEstimateData
end
end

open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory
open scoped ENNReal
open Chemotaxis
open Chemotaxis.Paper2.IntervalDomainSharpSemigroupEstimateData
open Chemotaxis.IntervalDomain
open Chemotaxis.HeatKernelGradientEstimates
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.CosineSpectrum
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.PDE.AnalyticSemigroupGen
open Chemotaxis.PDE.ResolventEstimate
open Chemotaxis.Paper2.IntervalDomainLemma21
open Chemotaxis.Paper2.IntervalSharpSpectralCalculus
open Chemotaxis.Paper2.IntervalSharpSpectralHolderEmbedding
open Chemotaxis.Paper2.IntervalSharpSpectralPhysicalFractionalDivergenceL2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem solution
    (p : CM2Params) :
    ( (∀ sigma delta : ℝ, 0 ≤ sigma → 0 < delta → delta < p.μ →
        ∃ C > 0, ∀ t > 0, ∀ u : intervalDomain.Point → ℝ,
          IntervalDomainSharpCoeffL2 u →
          (intervalDomainSharpSemigroupEstimateData p.μ).fractionalNorm
              sigma 2
              ((intervalDomainSharpSemigroupEstimateData p.μ).semigroup t u) ≤
            C * t ^ (-sigma) * Real.exp (-(delta * t)) *
              (intervalDomainSharpSemigroupEstimateData p.μ).lpNorm 2 u) ) ∧
      (∀ sigma : ℝ, 0 < sigma → sigma ≤ 1 →
        ∃ C > 0, ∀ t > 0, ∀ u : intervalDomain.Point → ℝ,
          MemLp (intervalDomainLift u) 2 (intervalMeasure 1) →
          IntervalDomainSharpFractionalMem sigma u →
          (intervalDomainSharpSemigroupEstimateData p.μ).lpNorm 2
              (fun x =>
                (intervalDomainSharpSemigroupEstimateData p.μ).semigroup
                  t u x - u x) ≤
            C * t ^ sigma *
              (intervalDomainSharpSemigroupEstimateData p.μ).fractionalNorm
                sigma 2 u) := by
  constructor
  · intro sigma delta hsigma hdelta hdelta_mu
    rcases shiftOneSpectralFractionalNorm_heat_decay_exists
        p.hμ hdelta hdelta_mu hsigma with ⟨C, hC, hbase⟩
    refine ⟨C, hC, ?_⟩
    intro t ht u hu
    rw [intervalDomainSharpSemigroupEstimateData_fractionalNorm_two,
      intervalDomainSharpSemigroupEstimateData_lpNorm_two]
    change
      shiftedSpectralFractionalNorm 1 sigma
          (intervalDomainSharpCoeff
            (intervalDomainSharpHeatSemigroup p.μ t u)) ≤
        C * t ^ (-sigma) * Real.exp (-(delta * t)) *
          coeffL2Norm (intervalDomainSharpCoeff u)
    rw [intervalDomainSharpCoeff_heatSemigroup p.hμ ht hu]
    exact hbase t ht (intervalDomainSharpCoeff u) hu
  · intro sigma hsigma hsigma_one
    rcases shiftedNeumannHeatDifferenceCoeff_shiftOneNorm_exists
        p.hμ hsigma hsigma_one with ⟨C, hC, hbase⟩
    refine ⟨C, hC, ?_⟩
    intro t ht u huMem hfrac
    rw [intervalDomainSharpSemigroupEstimateData_lpNorm_two,
      intervalDomainSharpSemigroupEstimateData_fractionalNorm_two]
    change
      coeffL2Norm
          (intervalDomainSharpCoeff
            (fun x => intervalDomainSharpHeatSemigroup p.μ t u x - u x)) ≤
        C * t ^ sigma *
          shiftedSpectralFractionalNorm 1 sigma
            (intervalDomainSharpCoeff u)
    rw [intervalDomainSharpCoeff_heatSemigroup_sub p.hμ ht huMem]
    exact hbase t ht (intervalDomainSharpCoeff u) hfrac
