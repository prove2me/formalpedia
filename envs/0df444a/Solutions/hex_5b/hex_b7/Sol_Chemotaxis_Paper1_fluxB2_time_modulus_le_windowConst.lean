-- Prove2me | solution 1 for Chemotaxis.Paper1.fluxB2_time_modulus_le_windowConst
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:14:17.490693+00:00
-- url     : https://prove2.me/submissions/62174759-ff81-468b-a44a-3970a606ea2f

import Definitions.hex_2a.hex_7a.Def_Chemotaxis_Paper1_WholeLineCauchyFluxC1Bootstrap
import Definitions.hex_6d.hex_4c.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityForcingPowerHolderNatural
import Definitions.hex_84.hex_d7.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityForcingPowerHolderWindow
import Mathlib
import Theorems.hex_42.hex_e9.Thm_Chemotaxis_Paper1_four_profile_secant_difference_bound_of_two_le

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
noncomputable section
namespace Chemotaxis.Paper1
theorem meanCoefficient_mul_sub (beta s r : ℝ) :
    meanCoefficient beta s r * (s - r) = s ^ beta - r ^ beta := by
  by_cases hsr : s = r
  · simp [meanCoefficient, hsr]
  · rw [meanCoefficient, if_neg hsr, div_mul_cancel₀]
    exact sub_ne_zero.mpr hsr
/-- For powers at least one, the canonical coefficient agrees with the
literal segment integral in the paper. -/
theorem integralMeanCoefficient_eq
    {beta s r : ℝ} (hbeta : 1 ≤ beta) :
    integralMeanCoefficient beta s r =
      meanCoefficient beta s r := by
  let path : ℝ → ℝ := fun tau => r + tau * (s - r)
  let pathDeriv : ℝ → ℝ := fun tau =>
    (beta * path tau ^ (beta - 1)) * (s - r)
  have hpath : ∀ tau : ℝ, HasDerivAt path (s - r) tau := by
    intro tau
    dsimp [path]
    convert (hasDerivAt_const tau r).add
      ((hasDerivAt_id tau).mul_const (s - r)) using 1 <;> (try rfl)
    ring
  have hderiv : ∀ tau ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun z => path z ^ beta) (pathDeriv tau) tau := by
    intro tau _htau
    dsimp [pathDeriv]
    convert (hpath tau).rpow_const (Or.inr hbeta) using 1; ring
  have hpath_cont : Continuous path := by
    dsimp [path]
    fun_prop
  have hpow_cont : Continuous (fun tau => path tau ^ (beta - 1)) :=
    hpath_cont.rpow_const (fun _ => Or.inr (by linarith))
  have hint : IntervalIntegrable pathDeriv MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    dsimp [pathDeriv]
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hmul :
      integralMeanCoefficient beta s r * (s - r) =
        s ^ beta - r ^ beta := by
    rw [integralMeanCoefficient]
    rw [← intervalIntegral.integral_mul_const]
    convert hftc using 1
    · apply intervalIntegral.integral_congr
      intro tau _htau
      dsimp [pathDeriv, path]
      congr 2
      ring_nf
    · dsimp [path]
      ring_nf
  by_cases hsr : s = r
  · subst r
    rw [integralMeanCoefficient, meanCoefficient, if_pos rfl]
    have hfun :
        (fun tau : ℝ =>
          beta * (tau * s + (1 - tau) * s) ^ (beta - 1)) =
          fun _tau : ℝ => beta * s ^ (beta - 1) := by
      funext tau
      congr 2
      ring
    rw [hfun, intervalIntegral.integral_const]
    simp
  · apply mul_right_cancel₀ (sub_ne_zero.mpr hsr)
    rw [hmul, meanCoefficient_mul_sub]
theorem meanCoefficient_abs_le
    {beta M s r : ℝ} (hbeta : 1 ≤ beta) (hM : 0 ≤ M)
    (hs : s ∈ Set.Icc (0 : ℝ) M) (hr : r ∈ Set.Icc (0 : ℝ) M) :
    |meanCoefficient beta s r| ≤ beta * M ^ (beta - 1) := by
  have hLip := rpow_m_lipschitz_on_Icc hbeta hM
  have hL0 : 0 ≤ rpowLip beta M := rpowLip_nonneg hbeta hM
  have hdist := hLip hs hr
  rw [edist_dist, edist_dist] at hdist
  have hpow : |s ^ beta - r ^ beta| ≤ rpowLip beta M * |s - r| := by
    have hdist' : dist (s ^ beta) (r ^ beta) ≤
        (Real.toNNReal (rpowLip beta M) : ℝ) * dist s r := by
      rw [← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at hdist
      exact hdist
    rw [Real.coe_toNNReal _ hL0] at hdist'
    simpa [Real.dist_eq] using hdist'
  by_cases hsr : s = r
  · rw [meanCoefficient, if_pos hsr, abs_of_nonneg
        (mul_nonneg (le_trans zero_le_one hbeta)
          (Real.rpow_nonneg hs.1 _))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hs.1 hs.2 (by linarith))
      (le_trans zero_le_one hbeta)
  · rw [meanCoefficient, if_neg hsr, abs_div]
    apply (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hsr))).2
    simpa [rpowLip] using hpow
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Real Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- The unit-power secant is identically one. -/
theorem meanCoefficient_one (s r : ℝ) :
    meanCoefficient 1 s r = 1 := by
  by_cases hsr : s = r
  · simp [meanCoefficient, hsr]
  · rw [meanCoefficient, if_neg hsr]
    simp only [Real.rpow_one]
    exact div_self (sub_ne_zero.mpr hsr)
/-- For `1 < beta < 2`, the fixed-reference secant of `s ↦ s^beta` is
`(beta-1)`-Holder in its moving endpoint, uniformly up to the origin. -/
theorem meanCoefficient_sub_abs_le_rpow_of_one_lt_of_lt_two
    {beta M s t r : ℝ}
    (hbeta1 : 1 < beta) (hbeta2 : beta < 2) (hM : 0 ≤ M)
    (hs : s ∈ Set.Icc (0 : ℝ) M)
    (ht : t ∈ Set.Icc (0 : ℝ) M)
    (hr : r ∈ Set.Icc (0 : ℝ) M) :
    |meanCoefficient beta s r -
        meanCoefficient beta t r| ≤
      beta * |s - t| ^ (beta - 1) := by
  have _ := hM
  let as : ℝ → ℝ := fun tau => tau * s + (1 - tau) * r
  let bt : ℝ → ℝ := fun tau => tau * t + (1 - tau) * r
  let C : ℝ := beta * |s - t| ^ (beta - 1)
  have hbeta : 1 ≤ beta := hbeta1.le
  have hq0 : 0 ≤ beta - 1 := by linarith
  have hq1 : beta - 1 ≤ 1 := by linarith
  have hbeta0 : 0 ≤ beta := le_trans zero_le_one hbeta
  have hC0 : 0 ≤ C :=
    mul_nonneg hbeta0 (Real.rpow_nonneg (abs_nonneg _) _)
  have hseg (tau : ℝ) (htau : tau ∈ Set.Icc (0 : ℝ) 1) :
      as tau ∈ Set.Icc (0 : ℝ) M ∧ bt tau ∈ Set.Icc (0 : ℝ) M := by
    have has := (convex_Icc (0 : ℝ) M).add_smul_sub_mem hr hs htau
    have hat := (convex_Icc (0 : ℝ) M).add_smul_sub_mem hr ht htau
    constructor
    · have heq : as tau = r + tau * (s - r) := by
        dsimp [as]
        ring
      rw [heq]
      exact has
    · have heq : bt tau = r + tau * (t - r) := by
        dsimp [bt]
        ring
      rw [heq]
      exact hat
  have hpoint (tau : ℝ) (htau : tau ∈ Set.Icc (0 : ℝ) 1) :
      |beta * (as tau ^ (beta - 1) - bt tau ^ (beta - 1))| ≤ C := by
    rcases hseg tau htau with ⟨has, hat⟩
    have hp := abs_nonneg_rpow_sub_rpow_le_abs_sub_rpow
      has.1 hat.1 hq0 hq1
    have htau0 : 0 ≤ tau := htau.1
    have htau1 : tau ≤ 1 := htau.2
    have hdiff : |as tau - bt tau| = tau * |s - t| := by
      rw [show as tau - bt tau = tau * (s - t) by
        dsimp [as, bt]
        ring]
      rw [abs_mul, abs_of_nonneg htau0]
    have htaupow : tau ^ (beta - 1) ≤ 1 := by
      simpa using Real.rpow_le_one htau0 htau1 hq0
    rw [abs_mul, abs_of_nonneg hbeta0]
    calc
      beta * |as tau ^ (beta - 1) - bt tau ^ (beta - 1)| ≤
          beta * |as tau - bt tau| ^ (beta - 1) :=
        mul_le_mul_of_nonneg_left hp hbeta0
      _ = beta * (tau ^ (beta - 1) * |s - t| ^ (beta - 1)) := by
        rw [hdiff, Real.mul_rpow htau0 (abs_nonneg _)]
      _ ≤ beta * (1 * |s - t| ^ (beta - 1)) := by
        gcongr
      _ = C := by simp [C]
  have hintS : IntervalIntegrable
      (fun tau : ℝ => beta * as tau ^ (beta - 1)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    apply Continuous.const_mul
    apply Continuous.rpow_const
    · dsimp [as]
      fun_prop
    · intro _
      exact Or.inr hq0
  have hintT : IntervalIntegrable
      (fun tau : ℝ => beta * bt tau ^ (beta - 1)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    apply Continuous.const_mul
    apply Continuous.rpow_const
    · dsimp [bt]
      fun_prop
    · intro _
      exact Or.inr hq0
  have hcoef :
      meanCoefficient beta s r - meanCoefficient beta t r =
        ∫ tau : ℝ in 0..1,
          beta * (as tau ^ (beta - 1) - bt tau ^ (beta - 1)) := by
    rw [← integralMeanCoefficient_eq hbeta,
      ← integralMeanCoefficient_eq hbeta]
    unfold integralMeanCoefficient
    rw [← intervalIntegral.integral_sub hintS hintT]
    apply intervalIntegral.integral_congr
    intro tau _
    dsimp [as, bt]
    ring
  rw [hcoef]
  simpa [Real.norm_eq_abs, abs_of_nonneg hC0] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (C := C)
      (f := fun tau : ℝ =>
        beta * (as tau ^ (beta - 1) - bt tau ^ (beta - 1)))
      (fun tau htau => by
        rw [Real.norm_eq_abs]
        exact hpoint tau (by
          simpa [Set.uIcc_of_le zero_le_one] using
            (Set.uIoc_subset_uIcc htau))))
/-- Pairing the sublinear secant with its positive reference removes the
singularity at zero.  This identity is valid for every `m ≥ 1`. -/
theorem meanCoefficient_mul_positive_reference
    {m s r : ℝ} (hm : 1 ≤ m) (hs : 0 ≤ s) (hr : 0 < r) :
    r * meanCoefficient (m - 1) s r =
      meanCoefficient m s r - s ^ (m - 1) := by
  have hr0 : 0 ≤ r := hr.le
  by_cases hsr : s = r
  · subst s
    rw [meanCoefficient, if_pos rfl,
      meanCoefficient, if_pos rfl]
    have hmul : r * r ^ (m - 2) = r ^ (m - 1) := by
      calc
        r * r ^ (m - 2) = r ^ (1 : ℝ) * r ^ (m - 2) := by
          rw [Real.rpow_one]
        _ = r ^ ((1 : ℝ) + (m - 2)) :=
          (Real.rpow_add hr 1 (m - 2)).symm
        _ = r ^ (m - 1) := by ring_nf
    calc
      r * ((m - 1) * r ^ (m - 1 - 1)) =
          (m - 1) * (r * r ^ (m - 2)) := by
        rw [show m - 1 - 1 = m - 2 by ring]
        ring
      _ = (m - 1) * r ^ (m - 1) := by rw [hmul]
      _ = m * r ^ (m - 1) - r ^ (m - 1) := by ring
  · apply mul_right_cancel₀ (sub_ne_zero.mpr hsr)
    rw [mul_assoc, meanCoefficient_mul_sub, sub_mul,
      meanCoefficient_mul_sub]
    have hpow : s ^ m = s ^ (m - 1) * s := by
      calc
        s ^ m = s ^ ((m - 1) + 1) := by congr 1; ring
        _ = s ^ (m - 1) * s ^ (1 : ℝ) :=
          Real.rpow_add_of_nonneg hs (by linarith) (by norm_num)
        _ = s ^ (m - 1) * s := by rw [Real.rpow_one]
    have hrpow : r ^ m = r ^ (m - 1) * r := by
      calc
        r ^ m = r ^ ((m - 1) + 1) := by congr 1; ring
        _ = r ^ (m - 1) * r ^ (1 : ℝ) :=
          Real.rpow_add_of_nonneg hr0 (by linarith) (by norm_num)
        _ = r ^ (m - 1) * r := by rw [Real.rpow_one]
    rw [hpow, hrpow]
    ring
theorem forcingTimeExponent_pos (p : CMParams) :
    0 < forcingTimeExponent p := by
  unfold forcingTimeExponent
  by_cases hm : p.m = 1
  · rw [if_pos hm]
    norm_num
  · rw [if_neg hm]
    have hm1 : 1 < p.m := lt_of_le_of_ne p.hm (Ne.symm hm)
    have hmin : 0 < min (1 : ℝ) (p.m - 1) :=
      lt_min zero_lt_one (by linarith)
    positivity
theorem forcingTimeExponent_le_half (p : CMParams) :
    forcingTimeExponent p ≤ 1 / 2 := by
  unfold forcingTimeExponent
  by_cases hm : p.m = 1
  · rw [if_pos hm]
  · rw [if_neg hm]
    have hmin : min (1 : ℝ) (p.m - 1) ≤ 1 := min_le_left _ _
    linarith
/-- On a unit time scale, every square-root modulus is also a modulus with
the natural forcing exponent. -/
theorem rpow_half_le_rpow_forcingTimeExponent
    (p : CMParams) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    d ^ (1 / 2 : ℝ) ≤ d ^ forcingTimeExponent p := by
  exact Real.rpow_le_rpow_of_exponent_ge' hd0 hd1
    (forcingTimeExponent_pos p).le
    (forcingTimeExponent_le_half p)
/-- Rewriting `b₂` through the logarithmic derivative removes the
sublinear secant `a_(m-1)` from the formula. -/
theorem fluxB2_eq_logDerivative_mul_regular_difference
    (p : CMParams) {u v : ℝ → ℝ → ℝ} {U : ℝ → ℝ} {q x : ℝ}
    (hu0 : 0 ≤ u q x) (hUpos : 0 < U x) :
    fluxB2 p u v U q x =
      p.m * (deriv U x / U x) * deriv (v q) x *
        (meanA p.m u U q x - (u q x) ^ (p.m - 1)) := by
  have hid := meanCoefficient_mul_positive_reference
    p.hm hu0 hUpos
  unfold fluxB2 meanA
  calc
    p.m * deriv U x * deriv (v q) x *
        meanCoefficient (p.m - 1) (u q x) (U x) =
      p.m * (deriv U x / U x) * deriv (v q) x *
        (U x * meanCoefficient (p.m - 1) (u q x) (U x)) := by
      field_simp [ne_of_gt hUpos]
    _ = p.m * (deriv U x / U x) * deriv (v q) x *
        (meanCoefficient p.m (u q x) (U x) -
          (u q x) ^ (p.m - 1)) := by rw [hid]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Real Set Topology
noncomputable section
namespace Chemotaxis.Paper1
theorem rpowSensitivityWindowConst_nonneg
    (p : CMParams) {M Hu : ℝ} (hM : 0 ≤ M) (hHu : 0 ≤ Hu) :
    0 ≤ rpowSensitivityWindowConst p M Hu := by
  unfold rpowSensitivityWindowConst
  split_ifs with hm hm2
  · exact le_rfl
  · exact Real.rpow_nonneg hHu _
  · exact mul_nonneg
      (mul_nonneg (by linarith [p.hm]) (Real.rpow_nonneg hM _)) hHu
/-- Fixed-constant form of the power-sensitivity estimate. -/
theorem rpow_sensitivity_time_modulus_le_windowConst
    (p : CMParams) {M Hu d s t : ℝ} {u : ℝ → ℝ → ℝ}
    (hM : 0 ≤ M) (hHu : 0 ≤ Hu) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (huM : ∀ q x, u q x ∈ Set.Icc (0 : ℝ) M)
    (huHolder : ∀ x,
      |u s x - u t x| ≤ Hu * d ^ (1 / 2 : ℝ)) :
    ∀ x,
      |(u s x) ^ (p.m - 1) - (u t x) ^ (p.m - 1)| ≤
        rpowSensitivityWindowConst p M Hu *
          d ^ forcingTimeExponent p := by
  by_cases hm : p.m = 1
  · intro x
    simp [rpowSensitivityWindowConst, forcingTimeExponent, hm]
  · have hm1 : 1 < p.m := lt_of_le_of_ne p.hm (Ne.symm hm)
    by_cases hm2 : p.m < 2
    · intro x
      have hp := abs_nonneg_rpow_sub_rpow_le_abs_sub_rpow
        (a := u s x) (b := u t x) (q := p.m - 1)
          (huM s x).1 (huM t x).1 (by linarith) (by linarith)
      have hbase := Real.rpow_le_rpow (abs_nonneg _)
        (huHolder x) (by linarith : 0 ≤ p.m - 1)
      calc
        |(u s x) ^ (p.m - 1) - (u t x) ^ (p.m - 1)| ≤
            |u s x - u t x| ^ (p.m - 1) := hp
        _ ≤ (Hu * d ^ (1 / 2 : ℝ)) ^ (p.m - 1) := hbase
        _ = Hu ^ (p.m - 1) * d ^ ((p.m - 1) / 2) := by
          rw [Real.mul_rpow hHu (Real.rpow_nonneg hd0 _),
            ← Real.rpow_mul hd0]
          congr 1
          ring_nf
        _ = rpowSensitivityWindowConst p M Hu *
            d ^ forcingTimeExponent p := by
          simp only [rpowSensitivityWindowConst,
            forcingTimeExponent, hm, hm2, if_false, if_true]
          rw [min_eq_right (by linarith : p.m - 1 ≤ 1)]
    · have hm2' : 2 ≤ p.m := le_of_not_gt hm2
      intro x
      have hp := abs_rpow_sub_rpow_le_of_mem_Icc
        (gamma := p.m - 1) (M := M) (by linarith) hM
          (huM s x) (huM t x)
      have hhalf := rpow_half_le_rpow_forcingTimeExponent p hd0 hd1
      calc
        |(u s x) ^ (p.m - 1) - (u t x) ^ (p.m - 1)| ≤
            (p.m - 1) * M ^ (p.m - 2) * |u s x - u t x| := by
          rw [show p.m - 1 - 1 = p.m - 2 by ring] at hp
          exact hp
        _ ≤ (p.m - 1) * M ^ (p.m - 2) *
            (Hu * d ^ (1 / 2 : ℝ)) := by
          exact mul_le_mul_of_nonneg_left (huHolder x)
            (mul_nonneg (by linarith) (Real.rpow_nonneg hM _))
        _ ≤ rpowSensitivityWindowConst p M Hu *
            d ^ forcingTimeExponent p := by
          simp only [rpowSensitivityWindowConst, hm, hm2,
            if_false]
          have hcoef : 0 ≤ (p.m - 1) * M ^ (p.m - 2) * Hu := by
            exact mul_nonneg
              (mul_nonneg (by linarith) (Real.rpow_nonneg hM _)) hHu
          calc
            (p.m - 1) * M ^ (p.m - 2) *
                (Hu * d ^ (1 / 2 : ℝ)) =
              ((p.m - 1) * M ^ (p.m - 2) * Hu) *
                d ^ (1 / 2 : ℝ) := by ring
            _ ≤ ((p.m - 1) * M ^ (p.m - 2) * Hu) *
                d ^ forcingTimeExponent p :=
              mul_le_mul_of_nonneg_left hhalf hcoef
theorem meanASensitivityWindowConst_nonneg
    (p : CMParams) {M Hu : ℝ} (hM : 0 ≤ M) (hHu : 0 ≤ Hu) :
    0 ≤ meanASensitivityWindowConst p M Hu := by
  unfold meanASensitivityWindowConst
  split_ifs with hm hm2
  · exact le_rfl
  · exact mul_nonneg (by linarith [p.hm]) (Real.rpow_nonneg hHu _)
  · exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (by linarith [p.hm]) (by linarith [p.hm]))
        (Real.rpow_nonneg hM _)) hHu
/-- Fixed-constant form of the `meanA p.m` sensitivity estimate. -/
theorem meanA_sensitivity_time_modulus_le_windowConst
    (p : CMParams) {M Hu d s t : ℝ}
    {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hM : 0 ≤ M) (hHu : 0 ≤ Hu) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (huM : ∀ q x, u q x ∈ Set.Icc (0 : ℝ) M)
    (hUM : ∀ x, U x ∈ Set.Icc (0 : ℝ) M)
    (huHolder : ∀ x,
      |u s x - u t x| ≤ Hu * d ^ (1 / 2 : ℝ)) :
    ∀ x,
      |meanA p.m u U s x - meanA p.m u U t x| ≤
        meanASensitivityWindowConst p M Hu *
          d ^ forcingTimeExponent p := by
  by_cases hm : p.m = 1
  · intro x
    simp [meanASensitivityWindowConst, meanA, hm,
      meanCoefficient_one]
  · have hm1 : 1 < p.m := lt_of_le_of_ne p.hm (Ne.symm hm)
    by_cases hm2 : p.m < 2
    · intro x
      have hsec :=
        meanCoefficient_sub_abs_le_rpow_of_one_lt_of_lt_two
          hm1 hm2 hM (huM s x) (huM t x) (hUM x)
      have hbase := Real.rpow_le_rpow (abs_nonneg _)
        (huHolder x) (by linarith : 0 ≤ p.m - 1)
      change |meanCoefficient p.m (u s x) (U x) -
          meanCoefficient p.m (u t x) (U x)| ≤ _
      calc
        |meanCoefficient p.m (u s x) (U x) -
            meanCoefficient p.m (u t x) (U x)| ≤
            p.m * |u s x - u t x| ^ (p.m - 1) := hsec
        _ ≤ p.m * (Hu * d ^ (1 / 2 : ℝ)) ^ (p.m - 1) :=
          mul_le_mul_of_nonneg_left hbase (by linarith [p.hm])
        _ = p.m * (Hu ^ (p.m - 1) * d ^ ((p.m - 1) / 2)) := by
          rw [Real.mul_rpow hHu (Real.rpow_nonneg hd0 _),
            ← Real.rpow_mul hd0]
          congr 2
          ring_nf
        _ = meanASensitivityWindowConst p M Hu *
            d ^ forcingTimeExponent p := by
          simp only [meanASensitivityWindowConst,
            forcingTimeExponent, hm, hm2, if_false, if_true]
          rw [min_eq_right (by linarith : p.m - 1 ≤ 1)]
          ring
    · have hm2' : 2 ≤ p.m := le_of_not_gt hm2
      intro x
      have hsec := four_profile_secant_difference_bound_of_two_le
        (m := p.m) (M := M) (a2 := u s x) (b2 := u t x)
          (a1 := U x) (b1 := U x) hm2' hM
          (huM s x) (huM t x) (hUM x) (hUM x)
      have hhalf := rpow_half_le_rpow_forcingTimeExponent p hd0 hd1
      change |meanCoefficient p.m (u s x) (U x) -
          meanCoefficient p.m (u t x) (U x)| ≤ _
      calc
        |meanCoefficient p.m (u s x) (U x) -
            meanCoefficient p.m (u t x) (U x)| ≤
            p.m * (p.m - 1) * M ^ (p.m - 2) *
              |u s x - u t x| := by simpa using hsec
        _ ≤ p.m * (p.m - 1) * M ^ (p.m - 2) *
            (Hu * d ^ (1 / 2 : ℝ)) := by
          exact mul_le_mul_of_nonneg_left (huHolder x)
            (mul_nonneg
              (mul_nonneg (by linarith [p.hm]) (by linarith))
              (Real.rpow_nonneg hM _))
        _ ≤ meanASensitivityWindowConst p M Hu *
            d ^ forcingTimeExponent p := by
          simp only [meanASensitivityWindowConst, hm, hm2, if_false]
          have hcoef :
              0 ≤ p.m * (p.m - 1) * M ^ (p.m - 2) * Hu := by
            exact mul_nonneg
              (mul_nonneg
                (mul_nonneg (by linarith [p.hm]) (by linarith))
                (Real.rpow_nonneg hM _)) hHu
          calc
            p.m * (p.m - 1) * M ^ (p.m - 2) *
                (Hu * d ^ (1 / 2 : ℝ)) =
              (p.m * (p.m - 1) * M ^ (p.m - 2) * Hu) *
                d ^ (1 / 2 : ℝ) := by ring
            _ ≤ (p.m * (p.m - 1) * M ^ (p.m - 2) * Hu) *
                d ^ forcingTimeExponent p :=
              mul_le_mul_of_nonneg_left hhalf hcoef
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter MeasureTheory Real Set Topology
open Chemotaxis

theorem solution
    (p : CMParams) {M Hu Blog d s t : ℝ}
    {u v : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hM : 0 ≤ M) (hHu : 0 ≤ Hu) (hBlog : 0 ≤ Blog)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (huC : ∀ q, IsCUnifBdd (u q))
    (huM : ∀ q x, u q x ∈ Set.Icc (0 : ℝ) M)
    (hUM : ∀ x, U x ∈ Set.Icc (0 : ℝ) M)
    (hUpos : ∀ x, 0 < U x)
    (hlog : ∀ x, |deriv U x / U x| ≤ Blog)
    (hvEq : ∀ q, v q = frozenElliptic p (u q))
    (huHolder : ∀ x,
      |u s x - u t x| ≤ Hu * d ^ (1 / 2 : ℝ)) :
    ∀ x,
      |fluxB2 p u v U s x - fluxB2 p u v U t x| ≤
        fluxB2TimeWindowConst p M Hu Blog *
          d ^ forcingTimeExponent p := by
  let CA := meanASensitivityWindowConst p M Hu
  let Cp := rpowSensitivityWindowConst p M Hu
  let Lγ : ℝ := rpowLip p.γ M
  let Qmax : ℝ := (p.m + 1) * M ^ (p.m - 1)
  let rho : ℝ := d ^ forcingTimeExponent p
  have hCA : 0 ≤ CA := meanASensitivityWindowConst_nonneg p hM hHu
  have hCp : 0 ≤ Cp := rpowSensitivityWindowConst_nonneg p hM hHu
  have hAdiff := meanA_sensitivity_time_modulus_le_windowConst
    p hM hHu hd0 hd1 huM hUM huHolder
  have hpdiff := rpow_sensitivity_time_modulus_le_windowConst
    p hM hHu hd0 hd1 huM huHolder
  have hLγ : 0 ≤ Lγ := rpowLip_nonneg p.hγ hM
  have hQmax : 0 ≤ Qmax := by
    dsimp only [Qmax]
    exact mul_nonneg (by linarith [p.hm]) (Real.rpow_nonneg hM _)
  have hrho : 0 ≤ rho := Real.rpow_nonneg hd0 _
  have hhalf := rpow_half_le_rpow_forcingTimeExponent p hd0 hd1
  intro x
  let Q : ℝ → ℝ := fun q =>
    meanA p.m u U q x - (u q x) ^ (p.m - 1)
  have hvxDiff0 := frozenElliptic_deriv_diff_uniform_abs_le p hM
    (huC s) (huC t) (huM s) (huM t) huHolder x
  have hvxDiff : |deriv (v s) x - deriv (v t) x| ≤
      Lγ * Hu * rho := by
    rw [hvEq s, hvEq t]
    calc
      |deriv (frozenElliptic p (u s)) x -
          deriv (frozenElliptic p (u t)) x| ≤
          Lγ * (Hu * d ^ (1 / 2 : ℝ)) := by
        simpa only [Lγ] using hvxDiff0
      _ = (Lγ * Hu) * d ^ (1 / 2 : ℝ) := by ring
      _ ≤ (Lγ * Hu) * rho :=
        mul_le_mul_of_nonneg_left hhalf (mul_nonneg hLγ hHu)
      _ = Lγ * Hu * rho := by ring
  have hvxT : |deriv (v t) x| ≤ M ^ p.γ := by
    rw [hvEq t]
    exact frozenElliptic_deriv_abs_le_rpow_of_Icc p hM
      (huC t) (huM t) x
  have hAS : |meanA p.m u U s x| ≤
      p.m * M ^ (p.m - 1) :=
    meanCoefficient_abs_le p.hm hM (huM s x) (hUM x)
  have hpowS : |(u s x) ^ (p.m - 1)| ≤ M ^ (p.m - 1) := by
    rw [abs_of_nonneg (Real.rpow_nonneg (huM s x).1 _)]
    exact Real.rpow_le_rpow (huM s x).1 (huM s x).2
      (by linarith [p.hm])
  have hQS : |Q s| ≤ Qmax := by
    dsimp only [Q, Qmax]
    calc
      |meanA p.m u U s x - (u s x) ^ (p.m - 1)| ≤
          |meanA p.m u U s x| + |(u s x) ^ (p.m - 1)| :=
        abs_sub _ _
      _ ≤ p.m * M ^ (p.m - 1) + M ^ (p.m - 1) :=
        add_le_add hAS hpowS
      _ = (p.m + 1) * M ^ (p.m - 1) := by ring
  have hQdiff : |Q s - Q t| ≤ (CA + Cp) * rho := by
    dsimp only [Q]
    calc
      |(meanA p.m u U s x - (u s x) ^ (p.m - 1)) -
          (meanA p.m u U t x - (u t x) ^ (p.m - 1))| ≤
        |meanA p.m u U s x - meanA p.m u U t x| +
          |(u s x) ^ (p.m - 1) - (u t x) ^ (p.m - 1)| := by
        have hdiff :
            (meanA p.m u U s x - (u s x) ^ (p.m - 1)) -
                (meanA p.m u U t x - (u t x) ^ (p.m - 1)) =
              (meanA p.m u U s x - meanA p.m u U t x) -
                ((u s x) ^ (p.m - 1) - (u t x) ^ (p.m - 1)) := by ring
        rw [hdiff]
        exact abs_sub _ _
      _ ≤ CA * rho + Cp * rho := by
        exact add_le_add
          (by simpa only [CA, rho] using hAdiff x)
          (by simpa only [Cp, rho] using hpdiff x)
      _ = (CA + Cp) * rho := by ring
  have hsRep := fluxB2_eq_logDerivative_mul_regular_difference
    p (u := u) (v := v) (U := U) (q := s) (x := x)
      (huM s x).1 (hUpos x)
  have htRep := fluxB2_eq_logDerivative_mul_regular_difference
    p (u := u) (v := v) (U := U) (q := t) (x := x)
      (huM t x).1 (hUpos x)
  rw [hsRep, htRep]
  have hsplit :
      deriv (v s) x * Q s - deriv (v t) x * Q t =
        (deriv (v s) x - deriv (v t) x) * Q s +
          deriv (v t) x * (Q s - Q t) := by ring
  rw [show
      p.m * (deriv U x / U x) * deriv (v s) x * Q s -
          p.m * (deriv U x / U x) * deriv (v t) x * Q t =
        (p.m * (deriv U x / U x)) *
          (deriv (v s) x * Q s - deriv (v t) x * Q t) by ring,
    hsplit, abs_mul]
  have hpLog : |p.m * (deriv U x / U x)| ≤ p.m * Blog := by
    rw [abs_mul, abs_of_nonneg (by linarith [p.hm])]
    exact mul_le_mul_of_nonneg_left (hlog x) (by linarith [p.hm])
  have hinner :
      |(deriv (v s) x - deriv (v t) x) * Q s +
          deriv (v t) x * (Q s - Q t)| ≤
        (Lγ * Hu * Qmax + M ^ p.γ * (CA + Cp)) * rho := by
    calc
      |(deriv (v s) x - deriv (v t) x) * Q s +
          deriv (v t) x * (Q s - Q t)| ≤
        |deriv (v s) x - deriv (v t) x| * |Q s| +
          |deriv (v t) x| * |Q s - Q t| := by
        simpa only [abs_mul] using abs_add_le
          ((deriv (v s) x - deriv (v t) x) * Q s)
          (deriv (v t) x * (Q s - Q t))
      _ ≤ (Lγ * Hu * rho) * Qmax +
          M ^ p.γ * ((CA + Cp) * rho) := by
        exact add_le_add
          (mul_le_mul hvxDiff hQS (abs_nonneg _)
            (mul_nonneg (mul_nonneg hLγ hHu) hrho))
          (mul_le_mul hvxT hQdiff (abs_nonneg _)
            (Real.rpow_nonneg hM _))
      _ = (Lγ * Hu * Qmax + M ^ p.γ * (CA + Cp)) * rho := by
        ring
  calc
    |p.m * (deriv U x / U x)| *
        |(deriv (v s) x - deriv (v t) x) * Q s +
          deriv (v t) x * (Q s - Q t)| ≤
      (p.m * Blog) *
        ((Lγ * Hu * Qmax + M ^ p.γ * (CA + Cp)) * rho) :=
      mul_le_mul hpLog hinner (abs_nonneg _)
        (mul_nonneg (by linarith [p.hm]) hBlog)
    _ = fluxB2TimeWindowConst p M Hu Blog *
        d ^ forcingTimeExponent p := by
      dsimp only [fluxB2TimeWindowConst, CA, Cp, Lγ, Qmax, rho]
      ring
