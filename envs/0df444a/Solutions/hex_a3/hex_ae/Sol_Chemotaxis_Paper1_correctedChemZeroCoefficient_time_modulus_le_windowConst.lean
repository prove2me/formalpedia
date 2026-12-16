-- Prove2me | solution 1 for Chemotaxis.Paper1.correctedChemZeroCoefficient_time_modulus_le_windowConst
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:14:07.508146+00:00
-- url     : https://prove2.me/submissions/f44f030b-d1e4-447d-9f9f-255af45cffc8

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
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The frozen elliptic values obey the same exponential-kernel difference
bound as their derivatives. -/
theorem frozenElliptic_diff_abs_le
    (p : CMParams) {u v : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hu_nonneg : ∀ x, 0 ≤ u x)
    (hv : IsCUnifBdd v) (hv_nonneg : ∀ x, 0 ≤ v x) (x : ℝ) :
    |frozenElliptic p u x - frozenElliptic p v x| ≤
      1 / 2 * ∫ y, Real.exp (-|x - y|) *
        |(u y) ^ p.γ - (v y) ^ p.γ| := by
  have hgu : IsCUnifBdd (fun y => (u y) ^ p.γ) :=
    rpow_cunif_bdd_of_nonneg p hu hu_nonneg
  have hgv : IsCUnifBdd (fun y => (v y) ^ p.γ) :=
    rpow_cunif_bdd_of_nonneg p hv hv_nonneg
  have hintu : Integrable
      (fun y => Real.exp (-1 * |x - y|) * (u y) ^ p.γ) :=
    by simpa [Real.sqrt_one] using
      (Psi_kernel_integrable_of_isCUnifBdd one_pos hgu x)
  have hintv : Integrable
      (fun y => Real.exp (-1 * |x - y|) * (v y) ^ p.γ) :=
    by simpa [Real.sqrt_one] using
      (Psi_kernel_integrable_of_isCUnifBdd one_pos hgv x)
  have hdiff :
      frozenElliptic p u x - frozenElliptic p v x =
        1 / 2 * ∫ y, Real.exp (-|x - y|) *
          ((u y) ^ p.γ - (v y) ^ p.γ) := by
    rw [frozenElliptic_eq_kernel_integral,
      frozenElliptic_eq_kernel_integral, ← mul_sub]
    rw [← integral_sub hintu hintv]
    congr 1
    apply integral_congr_ae
    filter_upwards with y
    have hexp : Real.exp (-1 * |x - y|) = Real.exp (-|x - y|) := by
      congr 1
      ring
    rw [hexp]
    ring
  rw [hdiff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hdiff_cunif :
      IsCUnifBdd (fun y => (u y) ^ p.γ - (v y) ^ p.γ) := by
    refine ⟨hgu.1.sub hgv.1, ?_⟩
    rcases hgu.2 with ⟨Bu, hBu⟩
    rcases hgv.2 with ⟨Bv, hBv⟩
    exact ⟨Bu + Bv, fun y =>
      le_trans (abs_sub _ _) (add_le_add (hBu y) (hBv y))⟩
  have habs_cunif :
      IsCUnifBdd (fun y => |(u y) ^ p.γ - (v y) ^ p.γ|) := by
    refine ⟨hdiff_cunif.1.abs, ?_⟩
    rcases hdiff_cunif.2 with ⟨B, hB⟩
    exact ⟨B, fun y => by simpa using hB y⟩
  have henv_int : Integrable
      (fun y => Real.exp (-|x - y|) *
        |(u y) ^ p.γ - (v y) ^ p.γ|) := by
    rcases habs_cunif.2 with ⟨B, hB⟩
    have hdom : Integrable (fun y => Real.exp (-|x - y|) * B) :=
      (exp_neg_abs_sub_integrable x).mul_const B
    have hmeas : AEStronglyMeasurable
        (fun y => Real.exp (-|x - y|) *
          |(u y) ^ p.γ - (v y) ^ p.γ|) volume :=
      ((by fun_prop : Continuous fun y : ℝ =>
          Real.exp (-|x - y|)).aestronglyMeasurable).mul
        habs_cunif.1.aestronglyMeasurable
    refine Integrable.mono' hdom hmeas (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_abs]
    exact mul_le_mul_of_nonneg_left (by simpa only [abs_abs] using hB y)
      (Real.exp_nonneg _)
  calc
    |∫ y, Real.exp (-|x - y|) *
        ((u y) ^ p.γ - (v y) ^ p.γ)|
        = ‖∫ y, Real.exp (-|x - y|) *
            ((u y) ^ p.γ - (v y) ^ p.γ)‖ :=
          (Real.norm_eq_abs _).symm
    _ ≤ ∫ y, ‖Real.exp (-|x - y|) *
          ((u y) ^ p.γ - (v y) ^ p.γ)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ y, Real.exp (-|x - y|) *
          |(u y) ^ p.γ - (v y) ^ p.γ| := by
        apply integral_congr_ae
        filter_upwards with y
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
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
/-- Uniform continuous dependence of the resolver value on a bounded
nonnegative profile. -/
theorem frozenElliptic_diff_uniform_abs_le
    (p : CMParams) {M D : ℝ} {u w : ℝ → ℝ}
    (hM : 0 ≤ M)
    (hu : IsCUnifBdd u) (hw : IsCUnifBdd w)
    (huM : ∀ x, u x ∈ Set.Icc (0 : ℝ) M)
    (hwM : ∀ x, w x ∈ Set.Icc (0 : ℝ) M)
    (hD : ∀ x, |u x - w x| ≤ D) (x : ℝ) :
    |frozenElliptic p u x - frozenElliptic p w x| ≤
      rpowLip p.γ M * D := by
  have hL0 : 0 ≤ rpowLip p.γ M := rpowLip_nonneg p.hγ hM
  have hpower : ∀ y,
      |(u y) ^ p.γ - (w y) ^ p.γ| ≤ rpowLip p.γ M * D := by
    intro y
    calc
      |(u y) ^ p.γ - (w y) ^ p.γ| ≤
          rpowLip p.γ M * |u y - w y| := by
        simpa only [rpowLip] using
          abs_rpow_sub_rpow_le_of_mem_Icc p.hγ hM (huM y) (hwM y)
      _ ≤ rpowLip p.γ M * D :=
        mul_le_mul_of_nonneg_left (hD y) hL0
  have hkernel :
      (∫ y, Real.exp (-|x - y|) *
          |(u y) ^ p.γ - (w y) ^ p.γ|) ≤
        ∫ y, Real.exp (-|x - y|) * (rpowLip p.γ M * D) := by
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall fun y =>
        mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)
    · exact (exp_neg_abs_sub_integrable x).mul_const _
    · exact Filter.Eventually.of_forall fun y =>
        mul_le_mul_of_nonneg_left (hpower y) (Real.exp_nonneg _)
  have hbase := frozenElliptic_diff_abs_le p hu
    (fun y => (huM y).1) hw (fun y => (hwM y).1) x
  calc
    |frozenElliptic p u x - frozenElliptic p w x| ≤
        1 / 2 * ∫ y, Real.exp (-|x - y|) *
          |(u y) ^ p.γ - (w y) ^ p.γ| := hbase
    _ ≤ 1 / 2 * ∫ y,
        Real.exp (-|x - y|) * (rpowLip p.γ M * D) := by
      exact mul_le_mul_of_nonneg_left hkernel (by norm_num)
    _ = rpowLip p.γ M * D := by
      rw [integral_mul_const, exp_neg_abs_sub_integral_eq]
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
/-- Every secant with exponent at least two is Lipschitz in its moving
endpoint, hence has the weaker natural forcing modulus. -/
theorem meanCoefficient_sub_abs_le_forcingTimeExponent_of_two_le
    (p : CMParams) {beta M Hu d s t r : ℝ}
    (hbeta : 2 ≤ beta) (hM : 0 ≤ M) (hHu : 0 ≤ Hu)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hs : s ∈ Set.Icc (0 : ℝ) M)
    (ht : t ∈ Set.Icc (0 : ℝ) M)
    (hr : r ∈ Set.Icc (0 : ℝ) M)
    (hHolder : |s - t| ≤ Hu * d ^ (1 / 2 : ℝ)) :
    |meanCoefficient beta s r - meanCoefficient beta t r| ≤
      (beta * (beta - 1) * M ^ (beta - 2) * Hu) *
        d ^ forcingTimeExponent p := by
  have hsec := four_profile_secant_difference_bound_of_two_le
    (m := beta) (M := M) (a2 := s) (b2 := t) (a1 := r) (b1 := r)
      hbeta hM hs ht hr hr
  have hhalf := rpow_half_le_rpow_forcingTimeExponent p hd0 hd1
  calc
    |meanCoefficient beta s r - meanCoefficient beta t r| ≤
        beta * (beta - 1) * M ^ (beta - 2) * |s - t| := by
      simpa using hsec
    _ ≤ beta * (beta - 1) * M ^ (beta - 2) *
        (Hu * d ^ (1 / 2 : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hHolder
        (mul_nonneg (mul_nonneg (by linarith) (by linarith))
          (Real.rpow_nonneg hM _))
    _ = (beta * (beta - 1) * M ^ (beta - 2) * Hu) *
        d ^ (1 / 2 : ℝ) := by ring
    _ ≤ (beta * (beta - 1) * M ^ (beta - 2) * Hu) *
        d ^ forcingTimeExponent p := by
      exact mul_le_mul_of_nonneg_left hhalf
        (mul_nonneg
          (mul_nonneg (mul_nonneg (by linarith) (by linarith))
            (Real.rpow_nonneg hM _)) hHu)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Real Set Topology
noncomputable section
namespace Chemotaxis.Paper1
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
    (p : CMParams) {M Hu d s t : ℝ}
    {u v : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hM : 0 ≤ M) (hHu : 0 ≤ Hu) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (huC : ∀ q, IsCUnifBdd (u q))
    (huM : ∀ q x, u q x ∈ Set.Icc (0 : ℝ) M)
    (hUM : ∀ x, U x ∈ Set.Icc (0 : ℝ) M)
    (hvEq : ∀ q, v q = frozenElliptic p (u q))
    (huHolder : ∀ x,
      |u s x - u t x| ≤ Hu * d ^ (1 / 2 : ℝ)) :
    ∀ x,
      |correctedChemZeroCoefficient p u v U s x -
          correctedChemZeroCoefficient p u v U t x| ≤
        correctedChemZeroTimeWindowConst p M Hu *
          d ^ forcingTimeExponent p := by
  let CA := meanASensitivityWindowConst p M Hu
  let Lγ : ℝ := rpowLip p.γ M
  let Cmg : ℝ := (p.m + p.γ) * (p.m + p.γ - 1) *
    M ^ (p.m + p.γ - 2) * Hu
  let rho : ℝ := d ^ forcingTimeExponent p
  have hCA : 0 ≤ CA := meanASensitivityWindowConst_nonneg p hM hHu
  have hAdiff := meanA_sensitivity_time_modulus_le_windowConst
    p hM hHu hd0 hd1 huM hUM huHolder
  have hLγ : 0 ≤ Lγ := rpowLip_nonneg p.hγ hM
  have hCmg : 0 ≤ Cmg := by
    dsimp only [Cmg]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (by linarith [p.hm, p.hγ])
          (by linarith [p.hm, p.hγ]))
        (Real.rpow_nonneg hM _)) hHu
  have hrho : 0 ≤ rho := Real.rpow_nonneg hd0 _
  have hhalf := rpow_half_le_rpow_forcingTimeExponent p hd0 hd1
  intro x
  have hvDiff0 := frozenElliptic_diff_uniform_abs_le p hM
    (huC s) (huC t) (huM s) (huM t) huHolder x
  have hvDiff : |v s x - v t x| ≤ Lγ * Hu * rho := by
    rw [hvEq s, hvEq t]
    calc
      |frozenElliptic p (u s) x - frozenElliptic p (u t) x| ≤
          Lγ * (Hu * d ^ (1 / 2 : ℝ)) := by
        simpa only [Lγ] using hvDiff0
      _ = (Lγ * Hu) * d ^ (1 / 2 : ℝ) := by ring
      _ ≤ (Lγ * Hu) * rho :=
        mul_le_mul_of_nonneg_left hhalf (mul_nonneg hLγ hHu)
      _ = Lγ * Hu * rho := by ring
  have hvT0 : 0 ≤ v t x := by
    rw [hvEq t]
    exact frozenElliptic_nonneg p (fun y => (huM t y).1) x
  have hvTle : v t x ≤ M ^ p.γ := by
    rw [hvEq t]
    exact frozenElliptic_le_of_rpow_le p (Real.rpow_nonneg hM _)
      (huC t).1 (fun y => (huM t y).1)
      (fun y => Real.rpow_le_rpow (huM t y).1 (huM t y).2
        (by linarith [p.hγ])) x
  have hvT : |v t x| ≤ M ^ p.γ := by
    rw [abs_of_nonneg hvT0]
    exact hvTle
  have hAS : |meanA p.m u U s x| ≤
      p.m * M ^ (p.m - 1) :=
    meanCoefficient_abs_le p.hm hM (huM s x) (hUM x)
  have hAmgDiff :
      |meanA (p.m + p.γ) u U s x -
          meanA (p.m + p.γ) u U t x| ≤ Cmg * rho := by
    have hsec :=
      meanCoefficient_sub_abs_le_forcingTimeExponent_of_two_le
        p (beta := p.m + p.γ) (M := M) (Hu := Hu) (d := d)
          (s := u s x) (t := u t x) (r := U x)
          (by linarith [p.hm, p.hγ]) hM hHu hd0 hd1
          (huM s x) (huM t x) (hUM x) (huHolder x)
    simpa only [meanA, Cmg, rho] using hsec
  unfold correctedChemZeroCoefficient
  have hprodSplit :
      v s x * meanA p.m u U s x -
          v t x * meanA p.m u U t x =
        (v s x - v t x) * meanA p.m u U s x +
          v t x * (meanA p.m u U s x - meanA p.m u U t x) := by
    ring
  rw [show
      (v s x * meanA p.m u U s x - meanA (p.m + p.γ) u U s x) -
          (v t x * meanA p.m u U t x -
            meanA (p.m + p.γ) u U t x) =
        (v s x * meanA p.m u U s x -
          v t x * meanA p.m u U t x) -
          (meanA (p.m + p.γ) u U s x -
            meanA (p.m + p.γ) u U t x) by ring,
    hprodSplit]
  calc
    |(v s x - v t x) * meanA p.m u U s x +
        v t x * (meanA p.m u U s x - meanA p.m u U t x) -
        (meanA (p.m + p.γ) u U s x -
          meanA (p.m + p.γ) u U t x)| ≤
      |v s x - v t x| * |meanA p.m u U s x| +
        |v t x| * |meanA p.m u U s x - meanA p.m u U t x| +
        |meanA (p.m + p.γ) u U s x -
          meanA (p.m + p.γ) u U t x| := by
      calc
        |(v s x - v t x) * meanA p.m u U s x +
            v t x * (meanA p.m u U s x - meanA p.m u U t x) -
            (meanA (p.m + p.γ) u U s x -
              meanA (p.m + p.γ) u U t x)| ≤
          |(v s x - v t x) * meanA p.m u U s x +
            v t x * (meanA p.m u U s x - meanA p.m u U t x)| +
            |meanA (p.m + p.γ) u U s x -
              meanA (p.m + p.γ) u U t x| := abs_sub _ _
        _ ≤ (|v s x - v t x| * |meanA p.m u U s x| +
              |v t x| *
                |meanA p.m u U s x - meanA p.m u U t x|) +
            |meanA (p.m + p.γ) u U s x -
              meanA (p.m + p.γ) u U t x| := by
          gcongr
          simpa only [abs_mul] using abs_add_le
            ((v s x - v t x) * meanA p.m u U s x)
            (v t x * (meanA p.m u U s x - meanA p.m u U t x))
    _ ≤ (Lγ * Hu * rho) * (p.m * M ^ (p.m - 1)) +
        M ^ p.γ * (CA * rho) + Cmg * rho := by
      exact add_le_add
        (add_le_add
          (mul_le_mul hvDiff hAS (abs_nonneg _)
            (mul_nonneg (mul_nonneg hLγ hHu) hrho))
          (mul_le_mul hvT (by simpa only [CA, rho] using hAdiff x)
            (abs_nonneg _) (Real.rpow_nonneg hM _)))
        hAmgDiff
    _ = correctedChemZeroTimeWindowConst p M Hu *
        d ^ forcingTimeExponent p := by
      dsimp only [correctedChemZeroTimeWindowConst, CA, Lγ, Cmg, rho]
      ring
