-- Prove2me | solution 1 for SqueezeSense.lemma_42
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-13T19:30:11.596757+00:00
-- url     : https://prove2.me/submissions/fad25bc7-8e03-48c5-b777-72b1610f7aef

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_9e.hex_c9.Def_SqueezeSense_Simplified

namespace SqueezeSense
open MeasureTheory ProbabilityTheory

def L42 : Prop :=
  ∀ (z : ℝ) (_hz : 1 ≤ z) (r : ℕ) (w : Fin r → E2) (_hw' : ∀ j, ‖w j‖ ≤ 1) (_hr : 2 ≤ r), eLpNorm (Br z r w) 1 volume ≤
      ENNReal.ofReal (3 * z * r * (0.91 : ℝ) ^ r + Real.exp (-(r : ℝ) ^ 2 / 2))

def L43 : Prop :=
  ∀ (z : ℝ) (_hz : 1 ≤ z) (r : ℕ) (w : Fin r → E2) (_hw' : ∀ j, ‖w j‖ ≤ 1) (_hr : 1 ≤ r), eLpNorm (Br z r w) 1 volume ≤
      ENNReal.ofReal (Real.exp (-(1 / 6) * Real.exp (-45 * z ^ 2 / 2)))

end SqueezeSense

-- NormGauss
section
open MeasureTheory

namespace SqueezeSense

theorem gauss_total (μ : E2) (v : ℝ) (hv : 0 < v) :
    intE2 (fun y => ENNReal.ofReal (g2 μ v y)) = 1 := by
  let b := (2 * v)⁻¹
  have hb : 0 < b := by unfold b; positivity
  have hn : ∫ y, g2 μ v y = 1 := by
    have h (y : E2) : -(‖y - μ‖ ^ 2) / (2 * v) = -b * ‖y - μ‖ ^ 2 := by
      unfold b
      ring
    simp only [g2, h]
    rw [integral_const_mul, integral_sub_right_eq_self (fun y : E2 => Real.exp (-b * ‖y‖ ^ 2)) μ,
      GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
    norm_num [E2, finrank_euclideanSpace, b]
    field_simp
  have hi : Integrable (g2 μ v) volume := by
    by_contra h
    have h0 := integral_undef h
    rw [hn] at h0
    exact one_ne_zero h0
  have hp : 0 ≤ᵐ[volume] (g2 μ v) := by
    refine ae_of_all _ fun y => ?_
    change 0 ≤ g2 μ v y
    unfold g2
    positivity
  rw [intE2, ← ofReal_integral_eq_lintegral_ofReal hi hp, hn, ENNReal.ofReal_one]

theorem coin_total : intE2 (fun y => ENNReal.ofReal (coinDens y)) = 1 := by
  let S := Set.Icc (0 : Fin 2 → ℝ) 1
  have hs : MeasurableSet S := measurableSet_Icc
  let C := WithLp.ofLp (p := 2) ⁻¹' S
  have hc : MeasurableSet C := hs.preimage (PiLp.volume_preserving_ofLp (Fin 2)).measurable
  have h (y : E2) : ENNReal.ofReal (coinDens y) = C.indicator (fun _ => (1 : ENNReal)) y := by
    have he : y ∈ C ↔ (0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1) := by
      change (∀ i, 0 ≤ y i) ∧ (∀ i, y i ≤ 1) ↔ _
      simp only [Fin.forall_fin_two]
      tauto
    simp [Set.indicator, he, coinDens, apply_ite ENNReal.ofReal]
  simp only [intE2, h]
  rw [lintegral_indicator hc, setLIntegral_one]
  rw [show volume C = volume S from
    (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hs.nullMeasurableSet]
  simp [S, Real.volume_Icc_pi]

end SqueezeSense
end

-- LargeHT
section
open MeasureTheory Metric
namespace SqueezeSense
namespace LargeHT

variable {r : ℕ}

private noncomputable def center (w : Fin r → E2) (η : Fin r → Bool) (β : Fin r → ℝ) : E2 :=
  ∑ j, (sgn (η j) * β j) • w j

private theorem center_bound (w : Fin r → E2) (hw' : ∀ j, ‖w j‖ ≤ 1)
    (η : Fin r → Bool) :
    ∀ᵐ β ∂ampBox r, ‖center w η β‖ ≤ 3*(r:ℝ)/2 := by
  have ha : ∀ᵐ x ∂(ampLaw : Measure ℝ), x ∈ Set.Icc (1/2:ℝ) (3/2) :=
    ae_restrict_mem measurableSet_Icc
  have hb : ∀ᵐ β ∂ampBox r, ∀ i, β i ∈ Set.Icc (1/2:ℝ) (3/2) :=
    ae_all_iff.mpr fun i => (measurePreserving_eval
      (fun _ : Fin r => (ampLaw : Measure ℝ)) i).quasiMeasurePreserving.ae ha
  filter_upwards [hb] with β hβ
  unfold center
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (3/2 : ℝ) ?_).trans ?_)
  · intro i _
    have hs : |sgn (η i)| = 1 := by unfold sgn; split <;> norm_num
    have h := hβ i
    rw [norm_smul, Real.norm_eq_abs, abs_mul, hs, one_mul, abs_of_nonneg (by linarith [h.1] : 0 ≤ β i)]
    exact mul_le_of_le_one_right (by linarith [h.1]) (hw' i) |>.trans h.2
  · simp [nsmul_eq_mul]
    linarith

private theorem tail_compare {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1/10)
    {μ y : E2} (hm : ‖μ‖ ≤ 3*(r:ℝ)/2) (hy : y ∉ ball (0 : E2) (15*(r:ℝ)/8)) :
    g2 μ v y ≤ 5 * Real.exp (-(9/16)*(r:ℝ)^2) * g2 μ (5*v) y := by
  have hnot : 15*(r:ℝ)/8 ≤ ‖y‖ := by simpa [Metric.mem_ball] using hy
  have h : 3*(r:ℝ)/8 ≤ ‖y-μ‖ := by linarith [norm_sub_norm_le y μ]
  have hs : (3*(r:ℝ)/8)^2 ≤ ‖y-μ‖^2 := by gcongr
  have hcmp : -‖y-μ‖^2 / (2*v) ≤ -(9/16)*(r:ℝ)^2 + -‖y-μ‖^2 / (2*(5*v)) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hv' (sq_nonneg (r:ℝ))]
  unfold g2
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcmp)
    (show 0 ≤ (2 * Real.pi * v)⁻¹ by positivity)).trans ?_
  rw [Real.exp_add]
  exact le_of_eq (by field_simp)

private theorem tail_prob {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1/10)
    {μ : E2} (hm : ‖μ‖ ≤ 3*(r:ℝ)/2) :
    (∫⁻ y in (ball (0 : E2) (15*(r:ℝ)/8))ᶜ, ‖g2 μ v y‖ₑ) ≤
      ENNReal.ofReal (5 * Real.exp (-(9/16)*(r:ℝ)^2)) := by
  let c := 5 * Real.exp (-(9/16)*(r:ℝ)^2)
  have hgoal : (∫⁻ y, ENNReal.ofReal (c * g2 μ (5*v) y)) = ENNReal.ofReal c := by
    have hg := gauss_total μ (5*v) (by positivity)
    unfold intE2 at hg
    have hc : 0 ≤ c := by unfold c; positivity
    simp_rw [ENNReal.ofReal_mul hc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hg, mul_one]
  change _ ≤ ENNReal.ofReal c
  rw [← hgoal]
  refine le_trans ?_ (lintegral_mono' (Measure.restrict_le_self (s :=
    (ball (0 : E2) (15*(r:ℝ)/8))ᶜ)) (le_refl _))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
  rw [Real.enorm_eq_ofReal (show 0 ≤ g2 μ v y by unfold g2; positivity)]
  exact ENNReal.ofReal_le_ofReal (tail_compare hv hv' hm hy)

private theorem kernel_cont (v : ℝ) (w : Fin r → E2) (η : Fin r → Bool) :
    Continuous (Function.uncurry (fun y : E2 => fun β => g2 (center w η β) v y)) := by
  unfold Function.uncurry center g2
  fun_prop

private theorem br_meas (z : ℝ) (w : Fin r → E2) :
    Measurable (Br z r w) := by
  have h (η : Fin r → Bool) :
      Measurable (fun y => ∫ β, g2 (center w η β) (vz z) y ∂ampBox r) := by
    unfold ampBox
    exact ((kernel_cont (vz z) w η).stronglyMeasurable.integral_prod_right
      (ν := Measure.pi fun _ : Fin r => (ampLaw : Measure ℝ))).measurable
  unfold Br avgAll
  unfold center at h
  fun_prop

private theorem mix_tail {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1/10)
    (w : Fin r → E2) (hw' : ∀ j, ‖w j‖ ≤ 1) (η : Fin r → Bool) :
    (∫⁻ y in (ball (0 : E2) (15*(r:ℝ)/8))ᶜ, ‖∫ β, g2 (center w η β) v y ∂ampBox r‖ₑ) ≤
      ENNReal.ofReal (5 * Real.exp (-(9/16)*(r:ℝ)^2)) := by
  let _ : IsProbabilityMeasure (ampBox r) := by unfold ampBox; infer_instance
  refine (lintegral_mono fun _ => enorm_integral_le_lintegral_enorm _).trans ?_
  rw [lintegral_lintegral_swap (show Measurable (Function.uncurry
    (fun y : E2 => fun β => ‖g2 (center w η β) v y‖ₑ)) from
    (kernel_cont v w η).measurable.enorm).aemeasurable]
  refine le_trans ?_ (le_of_eq (show (∫⁻ _β, ENNReal.ofReal
    (5 * Real.exp (-(9/16)*(r:ℝ)^2)) ∂ampBox r) = _ by simp))
  apply lintegral_mono_ae
  filter_upwards [center_bound w hw' η] with β hβ
  exact tail_prob hv hv' hβ

private theorem br_tail (z : ℝ) (hz : 1 ≤ z) (w : Fin r → E2) (hw' : ∀ j, ‖w j‖ ≤ 1) :
    (∫⁻ y in (ball (0 : E2) (15*(r:ℝ)/8))ᶜ, ‖Br z r w y‖ₑ) ≤
      ENNReal.ofReal (5 * Real.exp (-(9/16)*(r:ℝ)^2)) := by
  have hz0 : 0 < z := by linarith
  have hv : 0 < vz z := by unfold vz; positivity
  have hv' : vz z ≤ 1/10 := one_div_le_one_div_of_le (by norm_num) (by nlinarith : 10 ≤ 10*z^2)
  let f := fun η y => ∫ β, g2 (center w η β) (vz z) y ∂ampBox r
  have hf (η) : Measurable (f η) := by
    unfold f ampBox
    exact ((kernel_cont (vz z) w η).stronglyMeasurable.integral_prod_right
      (ν := Measure.pi fun _ : Fin r => (ampLaw : Measure ℝ))).measurable
  have he (y) : ‖Br z r w y‖ₑ ≤ ENNReal.ofReal ((2:ℝ)^r)⁻¹ * ∑ η, ‖f η y‖ₑ := by
    rw [Real.enorm_eq_ofReal_abs]
    simp_rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [Br, avgAll, abs_div, abs_of_pos (by positivity : 0 < (2:ℝ)^r), ← div_eq_inv_mul]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rfl
  refine (lintegral_mono he).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ (fun x _ => (hf x).enorm)]
  refine (mul_le_mul_right (Finset.sum_le_sum (fun η _ => mix_tail hv hv' w hw' η)) _).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ENNReal.inv_mul_cancel (by positivity)
      (by finiteness), one_mul]

end LargeHT
end SqueezeSense

namespace SqueezeSense
namespace LargeHT

private theorem disk_factor (r : ℕ) :
    (volume (ball (0 : E2) (15*(r:ℝ)/8))) ^ ((1:ℝ)/2) =
      ENNReal.ofReal (15*(r:ℝ)/8 * Real.sqrt Real.pi) := by
  rw [EuclideanSpace.volume_ball_fin_two, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_natCast_mul, ENNReal.ofReal_rpow_of_nonneg Real.pi_pos.le (by norm_num),
    ← Real.sqrt_eq_rpow, ENNReal.ofReal_mul (by positivity)]
  norm_num

private theorem disk_inner (z : ℝ) (hz : 1 ≤ z) {r : ℕ} (w : Fin r → E2)
    (h2 : eLpNorm (Br z r w) 2 volume ≤
      ENNReal.ofReal ((0.91:ℝ)^r * Real.sqrt (5/(2*Real.pi)) * z)) :
    (∫⁻ y in ball (0 : E2) (15*(r:ℝ)/8), ‖Br z r w y‖ₑ) ≤
      ENNReal.ofReal (3 * z * r * (0.91:ℝ)^r) := by
  have hz0 : 0 < z := by linarith
  rw [← eLpNorm_one_eq_lintegral_enorm]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (q := 2) (by norm_num)
    (br_meas z w).aestronglyMeasurable).trans ?_
  rw [Measure.restrict_apply_univ,
    show 1 / (1:ENNReal).toReal - 1/(2:ENNReal).toReal = (1:ℝ)/2 by norm_num,
    disk_factor]
  refine (mul_le_mul_left ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans h2) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h : Real.sqrt (5/(2*Real.pi)) * Real.sqrt Real.pi ≤ 8/5 := by
    rw [← Real.sqrt_mul (by positivity), show 5/(2*Real.pi)*Real.pi = 5/2 by field_simp]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ z * r * (0.91:ℝ)^r by positivity)]

private theorem tail_numeric {r : ℕ} (hr : 6 ≤ r) :
    5 * Real.exp (-(9/16)*(r:ℝ)^2) ≤ Real.exp (-(r:ℝ)^2 / 2) := by
  have hs : (6:ℝ) ≤ r := by exact_mod_cast hr
  have h : 5 ≤ Real.exp ((r:ℝ)^2 / 16) := by
    have he : 5 ≤ Real.exp (1+1) := by
      rw [Real.exp_add]
      nlinarith [Real.exp_one_gt_d9]
    exact he.trans (Real.exp_le_exp.mpr (by nlinarith))
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← Real.exp_add]
  ring_nf

end LargeHT
open LargeHT

/-- Convert the Fourier L² estimate to the stated L¹ bound. In the disk
use Cauchy–Schwarz, outside inflate the variance by five. The small
dimensions use the uniform overlap estimate directly. -/
theorem large_ht (h43 : L43) (h2 : ∀ (z : ℝ), 1 ≤ z → ∀ (r : ℕ) (w : Fin r → E2),
    eLpNorm (Br z r w) 2 volume ≤ ENNReal.ofReal ((0.91:ℝ)^r * Real.sqrt (5/(2*Real.pi)) * z)) :
    L42 := by
  intro z hz r w hw' hr
  have hz0 : 0 < z := by linarith
  by_cases h6 : 6 ≤ r
  · rw [eLpNorm_one_eq_lintegral_enorm, ← lintegral_add_compl _
        (measurableSet_ball (x := (0 : E2)) (ε := 15*(r:ℝ)/8)),
        ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add (disk_inner z hz w (h2 z hz r w))
      ((br_tail z hz w hw').trans (ENNReal.ofReal_le_ofReal (tail_numeric h6)))
  · refine (h43 z hz r w hw' (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
    refine (Real.exp_le_one_iff.mpr (by have := Real.exp_pos (-45*z^2/2); linarith)).trans ?_
    have hpow : (1:ℝ)/2 ≤ (0.91:ℝ)^r :=
      le_trans (by norm_num : (1:ℝ)/2 ≤ (0.91:ℝ)^5)
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
    refine le_trans ?_ (le_add_of_nonneg_right (Real.exp_pos _).le)
    calc
      (1:ℝ) ≤ 3 * 1 * 2 * (1/2) := by norm_num
      _ ≤ _ := by gcongr

end SqueezeSense
end

-- BrPhase
section
open MeasureTheory
open scoped Real RealInnerProductSpace

namespace SqueezeSense.BrPhase
noncomputable def wave (x : ℝ) : ℂ := Complex.exp (↑x * Complex.I)
lemma wave_norm (t : ℝ) : ‖wave t‖ = 1 := Complex.norm_exp_ofReal_mul_I t
lemma wave_add (t u : ℝ) : wave (t + u) = wave t * wave u := by
  rw [wave, wave, wave, Complex.ofReal_add, add_mul, Complex.exp_add]
lemma wave_sub (t : ℝ) :
    wave t - wave (-t) = ((Real.sin t : ℂ) * Complex.I) * 2 := by
  simp only [wave, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_sin]
  ring
lemma wave_sum {r : ℕ} (f : Fin r → ℝ) : wave (∑ i, f i) = ∏ i, wave (f i) := by
  simp only [wave, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]

noncomputable def aWave (t : ℝ) (η : Bool) : ℂ :=
  ∫ b, wave (sgn η * (b * t)) ∂(ampLaw : Measure ℝ)

private lemma aw_diff (t : ℝ) : aWave t false - aWave t true =
    ((↑(∫ b, Real.sin (b*t) ∂(ampLaw : Measure ℝ)) : ℂ) * Complex.I) * 2 := by
  have hi (η : Bool) : Integrable (fun b => wave (sgn η * (b*t))) (ampLaw : Measure ℝ) := by
    have hc : Continuous (fun b : ℝ => wave (sgn η * (b*t))) := by unfold wave; fun_prop
    exact hc.integrableOn_Icc
  unfold aWave
  rw [← integral_sub (hi _) (hi _), ← integral_complex_ofReal, ← integral_mul_const,
    ← integral_mul_const]
  apply integral_congr_ae
  refine ae_of_all _ fun b => ?_
  simpa [sgn] using wave_sub (b*t)

lemma aw_bound (h : ∀ t : ℝ, |∫ b : ℝ, Real.sin (b*t) ∂(ampLaw : Measure ℝ)| ≤ (0.91:ℝ))
    (t : ℝ) : ‖∑ η : Bool, (sgn η : ℂ) * aWave t η‖ ≤ 2 * (0.91:ℝ) := by
  have he : (∑ η : Bool, (sgn η : ℂ) * aWave t η) = aWave t false - aWave t true := by
    simp [sgn]; ring
  rw [he, aw_diff]
  simpa [norm_mul, Real.norm_eq_abs, mul_comm] using (mul_le_mul_of_nonneg_left (h t) (by norm_num : (0:ℝ) ≤ 2))

noncomputable def phase (x ξ : E2) : ℂ := wave (-2*Real.pi*⟪x,ξ⟫)
noncomputable def shift {r : ℕ} (w : Fin r → E2) (η : Fin r → Bool) (β : Fin r → ℝ) : E2 :=
  ∑ j, (sgn (η j) * β j) • w j

lemma phase_shift {r : ℕ} (w : Fin r → E2) (η : Fin r → Bool) (ξ : E2) :
    (∫ β, phase (shift w η β) ξ ∂ampBox r) =
      ∏ i, aWave (-2*Real.pi*⟪w i,ξ⟫) (η i) := by
  let f := fun i b => wave (sgn (η i) * (b * (-2*Real.pi*⟪w i,ξ⟫)))
  have he (β : Fin r → ℝ) : phase (shift w η β) ξ = ∏ i, f i (β i) := by
    rw [phase, shift, sum_inner, Finset.mul_sum, wave_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp [f]
    rw [real_inner_smul_left]
    congr 1
    ring
  simp_rw [he]
  exact integral_fintype_prod_eq_prod (E := fun _ : Fin r => ℝ)
    (μ := fun _ => (ampLaw : Measure ℝ)) f

lemma sign_prod {r : ℕ} (η : Fin r → Bool) :
    (-1 : ℂ)^hw η = ∏ i, (sgn (η i) : ℂ) := by
  have he (i : Fin r) : (sgn (η i) : ℂ) = if η i then (-1:ℂ) else 1 := by
    cases hi : η i <;> simp [sgn]
  simp_rw [he, ← Finset.prod_filter, Finset.prod_const]
  rfl

lemma weighted_phase_bound
    (h : ∀ t : ℝ, |∫ b : ℝ, Real.sin (b*t) ∂(ampLaw : Measure ℝ)| ≤ (0.91:ℝ))
    (r : ℕ) (w : Fin r → E2) (ξ : E2) :
    ‖(∑ η : Fin r → Bool, (-1 : ℂ) ^ hw η * (∫ β, phase (shift w η β) ξ ∂ampBox r)) /
        (2:ℂ)^r‖ ≤ (0.91:ℝ)^r := by
  simp_rw [phase_shift, sign_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin r => Bool)
    (fun i η => (sgn η : ℂ) * aWave (-2*Real.pi*⟪w i,ξ⟫) η), norm_div, norm_pow]
  rw [show ‖(2:ℂ)‖ = 2 by norm_num]
  rw [div_le_iff₀ (by positivity), norm_prod]
  calc
    _ ≤ ∏ _ : Fin r, (2 * (0.91:ℝ)) :=
      Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => aw_bound h _)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, mul_comm]

end SqueezeSense.BrPhase
end

-- BrGaussian
section
open MeasureTheory
open scoped FourierTransform Real RealInnerProductSpace
namespace SqueezeSense.BrPhase

lemma phaseFourier (f : E2 → ℂ) (ξ : E2) :
    𝓕 f ξ = ∫ y, phase y ξ * f y := by
  change VectorFourier.fourierIntegral 𝐞 volume (innerₗ E2) f ξ = _
  rw [Real.vector_fourierIntegral_eq_integral_exp_smul]
  rfl

lemma phase_norm (y ξ : E2) : ‖phase y ξ‖ = 1 := wave_norm _
lemma phase_continuous (ξ : E2) : Continuous (fun y => phase y ξ) := by
  unfold phase wave
  fun_prop

lemma shift_continuous {r : ℕ} (w : Fin r → E2) (η : Fin r → Bool) : Continuous (shift w η) := by
  unfold shift
  fun_prop

lemma gaussFourier (v : ℝ) (hv : 0 < v) (ξ : E2) :
    𝓕 (fun y : E2 => (g2 0 v y : ℂ)) ξ =
      ↑(Real.exp (-(2 * Real.pi ^ 2 * v) * ‖ξ‖^2)) := by
  let b : ℂ := ↑((2*v)⁻¹)
  have hb : 0 < b.re := by simp only [b, Complex.ofReal_re]; positivity
  have he (x : E2) : (g2 0 v x : ℂ) =
      ↑((2*Real.pi*v)⁻¹) * Complex.exp (-b * ↑‖x‖^2) := by
    simp only [g2, sub_zero, Complex.ofReal_mul, Complex.ofReal_exp]
    push_cast
    unfold b
    push_cast
    ring_nf
  simp_rw [he]
  rw [phaseFourier]
  simp_rw [mul_left_comm (phase _ _) (↑((2*Real.pi*v)⁻¹) : ℂ)]
  rw [integral_const_mul, ← phaseFourier, fourier_gaussian_innerProductSpace hb,
    Complex.ofReal_exp]
  have hdim : ((Module.finrank ℝ E2 : ℂ) / 2) = 1 := by
    simp [E2, finrank_euclideanSpace]
  rw [hdim, Complex.cpow_one, ← mul_assoc]
  have hx : ((↑((2*Real.pi*v)⁻¹)) : ℂ) * (↑Real.pi / b) = 1 := by
    have hv' : (v:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
    have hp' : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    unfold b
    push_cast
    field_simp
  rw [hx, one_mul]
  congr 1
  unfold b
  push_cast
  rw [div_inv_eq_mul]
  ring

lemma phase_gauss (μ : E2) (v : ℝ) (hv : 0 < v) (ξ : E2) :
    (∫ y, phase y ξ * (g2 μ v y : ℂ)) =
      phase μ ξ * ↑(Real.exp (-(2 * Real.pi ^ 2 * v) * ‖ξ‖ ^ 2)) := by
  rw [← gaussFourier _ hv, phaseFourier, ← integral_const_mul]
  rw [← integral_add_right_eq_self (fun y => phase y ξ * (g2 μ v y : ℂ)) μ]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [phase, inner_add_left, mul_add, wave_add, g2, add_sub_cancel_right, sub_zero]
  ring

lemma gauss_norm_one (μ : E2) (v : ℝ) (hv : 0 < v) :
    (∫ y, ‖g2 μ v y‖) = 1 := by
  have he (y : E2) : ‖g2 μ v y‖ = g2 μ v y := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold g2; positivity)]
  have hc : Continuous (g2 μ v) := by unfold g2; fun_prop
  simp_rw [he]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y =>
    show 0 ≤ g2 μ v y by unfold g2; positivity) hc.aestronglyMeasurable]
  simpa only [intE2, ENNReal.toReal_one] using congrArg ENNReal.toReal (gauss_total μ v hv)

lemma gi (μ : E2) (v : ℝ) (hv : 0 < v) : Integrable (g2 μ v) volume := by
  have hc : Continuous (g2 μ v) := by unfold g2; fun_prop
  by_contra h
  have hx := integral_undef (mt (integrable_norm_iff hc.aestronglyMeasurable).mp h)
  rw [gauss_norm_one μ v hv] at hx
  exact one_ne_zero hx
end SqueezeSense.BrPhase
end

-- BrFourier
section
open MeasureTheory
open scoped FourierTransform Real RealInnerProductSpace

namespace SqueezeSense
namespace BrPhase

variable {r : ℕ} (w : Fin r → E2) (η : Fin r → Bool)

local instance ib (n : ℕ) : IsProbabilityMeasure (ampBox n) := by unfold ampBox; infer_instance

private theorem v_pos {z : ℝ} (hz : 1 ≤ z) : 0 < vz z := by
  have : 0 < z := by linarith
  unfold vz
  positivity

private theorem cp (v : ℝ) :
    Continuous (fun p : (Fin r → ℝ) × E2 => g2 (shift w η p.1) v p.2) := by
  have hs := shift_continuous w η
  unfold g2
  fun_prop

private theorem ip (v : ℝ) (hv : 0 < v) :
    Integrable (fun p : (Fin r → ℝ) × E2 => g2 (shift w η p.1) v p.2)
      ((ampBox r).prod volume) := by
  apply (integrable_prod_iff (cp w η v).aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ (fun β => gi (shift w η β) v hv), ?_⟩
  simp_rw [gauss_norm_one _ v hv]
  exact integrable_const _

noncomputable def mix (v : ℝ) (y : E2) :=
  ∫ β, g2 (shift w η β) v y ∂ampBox r

lemma mixI (v : ℝ) (hv : 0 < v) : Integrable (mix w η v) volume :=
  (ip w η v hv).integral_prod_right

lemma mixC (v : ℝ) (hv : 0 < v) : Continuous (mix w η v) := by
  unfold mix
  have hβ (β : Fin r → ℝ) : Continuous (fun y => g2 (shift w η β) v y) := by
    unfold g2
    fun_prop
  have hy (y : E2) : Continuous (fun β => g2 (shift w η β) v y) := by
    have h := shift_continuous w η
    unfold g2
    fun_prop
  refine continuous_of_dominated (F := fun y β => g2 (shift w η β) v y) (μ := ampBox r)
    (bound := fun _ => (2*Real.pi*v)⁻¹)
    (fun x => (hy x).aestronglyMeasurable)
    (fun x => ae_of_all _ fun β => ?_) (integrable_const _)
    (ae_of_all _ hβ)
  change ‖g2 (shift w η β) v x‖ ≤ (2*Real.pi*v)⁻¹
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ g2 (shift w η β) v x by unfold g2; positivity)]
  unfold g2
  apply mul_le_of_le_one_right (by positivity)
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (by positivity))

private lemma mix_fourier (v : ℝ) (hv : 0 < v) (ξ : E2) :
    (∫ y, phase y ξ * (mix w η v y : ℂ)) =
      (∫ β, phase (shift w η β) ξ ∂ampBox r) * ↑(Real.exp (-(2 * Real.pi ^ 2 * v) * ‖ξ‖ ^ 2)) := by
  let f := fun (β : Fin r → ℝ) (y : E2) => phase y ξ * (g2 (shift w η β) v y : ℂ)
  have hf : Integrable (Function.uncurry f) ((ampBox r).prod volume) := by
    have hc : Continuous (Function.uncurry f) :=
      ((phase_continuous ξ).comp continuous_snd).mul (Complex.continuous_ofReal.comp (cp w η v))
    apply (ip w η v hv).mono hc.aestronglyMeasurable
    exact ae_of_all _ fun x => by
      simp only [Function.uncurry, f, norm_mul, phase_norm, one_mul, Complex.norm_real, le_refl]
  have hh (β : Fin r → ℝ) : (∫ y, f β y) =
      phase (shift w η β) ξ * ↑(Real.exp (-(2 * Real.pi ^ 2 * v) * ‖ξ‖ ^ 2)) :=
    phase_gauss _ v hv ξ
  have he (y : E2) : phase y ξ * (mix w η v y : ℂ) =
      ∫ β, f β y ∂ampBox r := by
    unfold mix f
    rw [integral_const_mul, integral_complex_ofReal]
  simp_rw [he]
  rw [← integral_integral_swap hf]
  simp_rw [hh]
  rw [integral_mul_const]

lemma mix_fourier_sum (v : ℝ) (hv : 0 < v) (w : Fin r → E2) (ξ : E2) :
    (∫ y, phase y ξ * (∑ η : Fin r → Bool, (-1:ℂ)^hw η * ↑(mix w η v y))) =
      (∑ η : Fin r → Bool, (-1 : ℂ) ^ hw η * (∫ β, phase (shift w η β) ξ ∂ampBox r)) *
        ↑(Real.exp (-(2 * Real.pi ^ 2 * v) * ‖ξ‖ ^ 2)) := by
  have hi (η : Fin r → Bool) :
      Integrable (fun y => phase y ξ * (mix w η v y : ℂ)) volume := by
    apply (mixI w η v hv).mono
      ((phase_continuous ξ).mul (Complex.continuous_ofReal.comp (mixC w η v hv))).aestronglyMeasurable
    exact ae_of_all _ fun y => by simp [phase_norm]
  simp_rw [Finset.mul_sum, mul_left_comm (phase _ _) ((-1 : ℂ) ^ _)]
  rw [integral_finsetSum _ (fun η _ => (hi η).const_mul ((-1:ℂ)^hw η)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [integral_const_mul, mix_fourier w η v hv, ← mul_assoc]

end BrPhase
open BrPhase

theorem br_integrable (z : ℝ) (hz : 1 ≤ z) (r : ℕ) (w : Fin r → E2) :
    Integrable (Br z r w) volume := by
  exact (integrable_finsetSum Finset.univ (fun η _ =>
    (mixI w η (vz z) (v_pos hz)).const_mul ((-1:ℝ) ^ hw η))).div_const (2 ^ r)

theorem br_continuous (z : ℝ) (hz : 1 ≤ z) (r : ℕ) (w : Fin r → E2) :
    Continuous (Br z r w) := by
  exact (continuous_finsetSum Finset.univ (fun η _ =>
    (mixC w η (vz z) (v_pos hz)).const_mul ((-1:ℝ) ^ hw η))).div_const (2 ^ r)

theorem br_fourier_bound
    (h : ∀ t : ℝ, |∫ b : ℝ, Real.sin (b*t) ∂(ampLaw : Measure ℝ)| ≤ (0.91:ℝ))
    (z : ℝ) (hz : 1 ≤ z) (r : ℕ) (w : Fin r → E2) (ξ : E2) :
    ‖𝓕 (fun x : E2 => (Br z r w x : ℂ)) ξ‖ ≤
      (0.91:ℝ)^r * Real.exp (-(2 * Real.pi ^ 2 * vz z) * ‖ξ‖^2) := by
  have he (x : E2) : (Br z r w x : ℂ) =
      (∑ η : Fin r → Bool, (-1:ℂ)^hw η * ↑(mix w η (vz z) x)) / (2:ℂ)^r := by
    unfold Br avgAll
    push_cast
    rfl
  rw [phaseFourier]
  simp_rw [he, ← mul_div_assoc]
  rw [integral_div, mix_fourier_sum (vz z) (v_pos hz), mul_div_right_comm, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (weighted_phase_bound h r w ξ) (Real.exp_pos _).le

end SqueezeSense
end

-- SineAmp
section
open MeasureTheory Real
namespace SqueezeSense

/-- A quadratic upper bound on sinc near the origin. -/
private lemma amp_sinc_short (t : ℝ) (ht : 0 < t) (hu : t ≤ 1.5) :
    sin (t/2) / (t/2) ≤ 1 - 0.04*t^2 := by
  have h := (abs_le.mp (sin_bound (x := t/2) (by rw [abs_of_pos (by positivity)]; linarith))).2
  rw [abs_of_pos (by positivity)] at h
  have hpow : t^2 ≤ (1.5:ℝ)^2 := by gcongr
  rw [div_le_iff₀ (by positivity)]
  linarith only [h, mul_le_mul_of_nonneg_right hpow (show 0 ≤ t^3 by positivity),
    show 0 ≤ t^3 by positivity]

/-- For larger arguments the ratio sin x / x decreases up to π by concavity. -/
private lemma amp_sinc_long (x : ℝ) (hx : 0.75 ≤ x) :
    |sin x / x| ≤ (0.91:ℝ) := by
  have hp : 0 < x := by linarith
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  by_cases hx' : x ≤ π
  · rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hp.le hx')]
    let a := (0.75:ℝ)/x
    have ha : 0 < a := by unfold a; positivity
    have h1 : a ≤ 1 := by unfold a; rw [div_le_iff₀ hp]; linarith
    have hax : a*x = 0.75 := div_mul_cancel₀ _ hp.ne'
    have h := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl, pi_pos.le⟩
      ⟨hp.le, hx'⟩ (sub_nonneg.mpr h1) ha.le (by ring : 1-a+a=1)
    simp only [smul_eq_mul, sin_zero, mul_zero, zero_add, hax] at h
    have hs := amp_sinc_short 1.5 (by norm_num) (by norm_num)
    rw [div_le_iff₀ (by norm_num), show (1.5:ℝ)/2 = 0.75 by norm_num] at hs
    exact le_of_mul_le_mul_left (by linarith only [h, hax, hs]) ha
  · linarith [abs_sin_le_one x, pi_gt_three]

private lemma amp_sine_middle (t : ℝ) (hl : 0.9 ≤ t) (hu : t ≤ 1.5) :
    sin t ≤ 1 - 0.47 * (1.57 - t)^2 := by
  have hp : 0 ≤ π/2-t := by linarith [pi_gt_d2]
  have hq : π/2-t ≤ 0.7 := by linarith [pi_lt_d2]
  have hcos := (abs_le.mp (cos_bound (x := π/2 - t) (by rw [abs_of_nonneg hp]; linarith))).2
  rw [abs_of_nonneg hp, cos_pi_div_two_sub] at hcos
  have h2 : (π/2-t)^2 ≤ (0.7:ℝ)^2 := by gcongr
  have hs : (1.57-t)^2 ≤ (π/2-t)^2 := by gcongr <;> linarith [pi_gt_d2]
  linarith only [hcos, hs, mul_le_mul_of_nonneg_right h2 (sq_nonneg (π/2-t)), sq_nonneg (π/2-t)]

private lemma amp_product_bound (t : ℝ) (ht : 0 < t) :
    |sin t * (sin (t/2) / (t/2))| ≤ (0.91:ℝ) := by
  rw [abs_mul]
  by_cases hbig : 1.5 ≤ t
  · exact (mul_le_mul (abs_sin_le_one t) (amp_sinc_long _ (by linarith))
      (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hu : t ≤ 1.5 := le_of_not_ge hbig
  have hs := sin_nonneg_of_nonneg_of_le_pi ht.le (by linarith [pi_gt_three])
  have hx := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ t/2 by positivity) (by linarith [pi_gt_three])
  rw [abs_of_nonneg hs, abs_of_nonneg (div_nonneg hx (by positivity))]
  by_cases hsmall : t ≤ 0.9
  · have h1 := (div_le_iff₀ (by positivity : 0 < t/2)).mpr
      (show sin (t/2) ≤ 1 * (t/2) from by rw [one_mul]; exact sin_le (by positivity))
    exact (mul_le_of_le_one_right hs h1).trans ((sin_le ht.le).trans (by linarith))
  refine (mul_le_mul (amp_sine_middle t (by linarith) hu) (amp_sinc_short t ht hu)
    (div_nonneg hx (by positivity)) (hs.trans (amp_sine_middle t (by linarith) hu))).trans ?_
  have ht2 : t^2 ≤ (1.5:ℝ)^2 := by gcongr
  have hq : 0.42 ≤ 0.47 * (1 - 0.04*t^2) := by linarith
  linarith only [mul_le_mul_of_nonneg_right hq (sq_nonneg (1.57-t)),
    sq_nonneg (0.46*t-0.42*1.57)]

private lemma sine_amp_pos (t : ℝ) (ht : 0 < t) :
    |∫ b : ℝ, Real.sin (b*t) ∂(ampLaw : Measure ℝ)| ≤ (0.91:ℝ) := by
  change |∫ b in Set.Icc (1/2 : ℝ) (3/2), Real.sin (b*t)| ≤ _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (by norm_num : (1/2:ℝ) ≤ 3/2), intervalIntegral.integral_comp_mul_right Real.sin ht.ne',
    integral_sin, Real.cos_sub_cos, smul_eq_mul,
    show ((1/2:ℝ)*t + 3/2*t)/2 = t by ring,
    show ((1/2:ℝ)*t - 3/2*t)/2 = -(t/2) by ring, Real.sin_neg]
  convert amp_product_bound t ht using 2
  ring

theorem sine_amp (t : ℝ) : |∫ b : ℝ, Real.sin (b*t) ∂(ampLaw : Measure ℝ)| ≤ (0.91:ℝ) := by
  rcases lt_trichotomy t 0 with h | h | h
  · simpa only [mul_neg, Real.sin_neg, integral_neg, abs_neg] using sine_amp_pos (-t) (by linarith)
  · subst t
    norm_num
  · exact sine_amp_pos t h

end SqueezeSense
end

-- FourierEnergy
section
open MeasureTheory FourierTransform
namespace SqueezeSense

private theorem int_exp_norm (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : E2 => Real.exp (-a * ‖x‖^2)) volume := by
  by_contra h
  have h0 := integral_undef h
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm ha] at h0
  exact (ne_of_gt (by positivity)) h0

/-- Fourier inversion and integral duality on the real plane.
Only an integrable Gaussian upper bound on the Fourier transform is needed. -/
theorem gaussian_fourier_energy (f : E2 → ℝ) (hi : Integrable f volume)
    (hc : Continuous f) (a C : ℝ) (ha : 0 < a)
    (h : ∀ ξ : E2, ‖𝓕 (fun x : E2 => (f x : ℂ)) ξ‖ ≤ C * Real.exp (-a * ‖ξ‖^2)) :
    (∫⁻ y, ENNReal.ofReal (f y ^ 2)) ≤ ENNReal.ofReal (C^2 * (Real.pi / (2*a))) := by
  let F := fun x => (f x : ℂ)
  have hf : Integrable F volume := hi.ofReal
  have hcf : Continuous F := Complex.continuous_ofReal.comp hc
  have hcont : Continuous (𝓕 F) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  have hft : Integrable (𝓕 F) volume :=
    ((int_exp_norm a ha).const_mul C).mono' hcont.aestronglyMeasurable (ae_of_all _ h)
  have inv := hcf.fourierInv_fourier_eq hf hft
  have hb (x : E2) : ‖f x‖ ≤ ∫ y, ‖𝓕 F y‖ := by
    rw [← Complex.norm_real]
    change ‖F x‖ ≤ _
    nth_rw 1 [← inv, Real.fourierInv_eq_fourier_neg]
    exact VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
      (innerₗ E2) (𝓕 F) (-x)
  have hs : Integrable (fun x => f x ^ 2) volume := by
    simpa only [sq] using hi.bdd_mul hi.aestronglyMeasurable (ae_of_all _ hb)
  have hswap : (∫ x, 𝓕 F x * 𝓕 F (-x)) = ∫ x, F x * F x := by
    have sw : (∫ x, 𝓕 F x • 𝓕 F (-x)) = ∫ x, F x • 𝓕 (fun x => 𝓕 F (-x)) x := by
      simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ E2)
        Real.continuous_fourierChar continuous_inner hf hft.comp_neg
    rw [← Real.fourierInv_eq_fourier_comp_neg, inv] at sw
    exact sw
  have hmajor := (int_exp_norm (2*a) (by positivity)).const_mul (C^2)
  have hbound : ∀ x, ‖𝓕 F x * 𝓕 F (-x)‖ ≤ C ^ 2 * Real.exp (-(2*a) * ‖x‖^2) := by
    intro x
    rw [norm_mul]
    refine (mul_le_mul (h x) (h (-x)) (norm_nonneg _) ((norm_nonneg _).trans (h x))).trans ?_
    rw [norm_neg, mul_mul_mul_comm, ← Real.exp_add, ← sq]
    apply le_of_eq
    ring_nf
  have he := norm_integral_le_of_norm_le hmajor (ae_of_all _ hbound)
  rw [hswap, integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)] at he
  have hf2 : (∫ x, F x * F x) = Complex.ofReal (∫ x, f x ^ 2) := by
    rw [← integral_complex_ofReal]
    simp only [sq, F, Complex.ofReal_mul]
  have hn : 0 ≤ ∫ x, f x ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  rw [hf2, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn] at he
  norm_num [E2, finrank_euclideanSpace] at he
  rw [← ofReal_integral_eq_lintegral_ofReal hs (ae_of_all _ (fun _ => sq_nonneg _))]
  exact ENNReal.ofReal_le_ofReal he

theorem br_l2_of_fourier (z : ℝ) (hz : 1 ≤ z) (r : ℕ) (w : Fin r → E2)
    (hi : Integrable (Br z r w) volume) (hc : Continuous (Br z r w))
    (h : ∀ ξ : E2, ‖𝓕 (fun x : E2 => (Br z r w x : ℂ)) ξ‖ ≤
      (0.91:ℝ)^r * Real.exp (-(2 * Real.pi ^ 2 * vz z) * ‖ξ‖^2)) :
    eLpNorm (Br z r w) 2 volume ≤
      ENNReal.ofReal ((0.91:ℝ)^r * Real.sqrt (5/(2*Real.pi)) * z) := by
  have hz0 : 0 < z := by linarith
  have ha : 0 < 2 * Real.pi ^ 2 * vz z := by unfold vz; positivity
  have hh := gaussian_fourier_energy (Br z r w) hi hc _ _ ha h
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2)).mp
  rw [ENNReal.rpow_two, ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity)]
  have hsq (f : E2 → ℝ) :
      eLpNorm f 2 volume ^ 2 = ∫⁻ y, ENNReal.ofReal (f y ^ 2) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)]
    norm_num only [ENNReal.toReal_ofNat]
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num [Real.enorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _)]
  rw [hsq]
  refine hh.trans (le_of_eq (congrArg ENNReal.ofReal ?_))
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  unfold vz
  field_simp
  ring
end SqueezeSense
end

-- PairGauss
section
namespace SqueezeSense
open MeasureTheory

private lemma gauss_prod_center (z : ℝ) (u v y : E2) :
    g2 u (vz z) y * g2 v (vz z) y =
      Real.exp (-(5 / 2) * z ^ 2 * ‖u-v‖^2) *
        (g2 ((1/2:ℝ) • (u+v)) (vz z) y)^2 := by
  have he (x : E2) : -(‖y - x‖ ^ 2) / (2 * vz z) =
      -5 * z^2 * ‖y-x‖^2 := by
    rw [vz, div_eq_mul_inv, mul_inv, one_div, inv_inv]
    ring
  unfold g2
  simp only [he]
  rw [mul_mul_mul_comm, ← Real.exp_add, mul_pow, pow_two (Real.exp _), ← Real.exp_add,
    mul_left_comm (Real.exp _), ← Real.exp_add, ← pow_two]
  congr 2
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs]
  ring

private lemma abs_pair_real {P Q R δ : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (h : 2*δ*R^2 ≤ P*Q) :
    |P-Q|/2 + 2*δ*R ≤ ((1+δ)/2)*(P+Q) := by
  have h₁ : 4*δ*R ≤ δ*P+2*Q := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    linarith only [mul_le_mul_of_nonneg_left h hδ, sq_nonneg (δ*P-2*Q)]
  have h₂ : 4*δ*R ≤ δ*Q+2*P := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    linarith only [mul_le_mul_of_nonneg_left h hδ, sq_nonneg (δ*Q-2*P)]
  rcases le_total P Q with h' | h'
  · rw [abs_of_nonpos (sub_nonpos.mpr h')]
    linarith [mul_nonneg hδ hP]
  · rw [abs_of_nonneg (sub_nonneg.mpr h')]
    linarith [mul_nonneg hδ hQ]

private lemma gauss_int (μ : E2) (z : ℝ) (hz : 1 ≤ z) :
    Integrable (g2 μ (vz z)) volume ∧ (∫ y, g2 μ (vz z) y) = 1 := by
  have hn : ∀ y, 0 ≤ g2 μ (vz z) y := fun y => by unfold g2 vz; positivity
  have hz0 : 0 < z := by linarith
  have h := gauss_total μ (vz z) (by unfold vz; positivity)
  have hi : Integrable (g2 μ (vz z)) volume := by
    refine ⟨(show Continuous (g2 μ (vz z)) from by unfold g2; fun_prop).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp_rw [Real.enorm_eq_ofReal (hn _)]
    exact lt_of_eq_of_lt h ENNReal.one_lt_top
  exact ⟨hi, ENNReal.ofReal_eq_one.mp ((ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ hn)).trans h)⟩

/-- Gaussian overlap via a pointwise majorant involving the midpoint density. -/
theorem gauss_pair_l1 (z : ℝ) (hz : 1 ≤ z) (u v : E2) (D : ℝ) (h : ‖u - v‖ ^ 2 ≤ D) :
    (∫⁻ y, ENNReal.ofReal (|g2 u (vz z) y - g2 v (vz z) y| / 2)) ≤
      ENNReal.ofReal (1 - Real.exp (-(5 / 2) * z^2 * D) / 2) := by
  let δ := Real.exp (-(5 / 2) * z^2 * D) / 2
  let m := (1/2:ℝ) • (u+v)
  let P := g2 u (vz z)
  let Q := g2 v (vz z)
  let R := g2 m (vz z)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have ha (y : E2) : |P y-Q y|/2 + 2*δ*R y ≤ ((1+δ)/2)*(P y+Q y) := by
    refine abs_pair_real (by unfold P g2 vz; positivity) (by unfold Q g2 vz; positivity)
      (by unfold R g2 vz; positivity) hδ ?_
    dsimp only [P,Q,R,m,δ]
    rw [gauss_prod_center, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    exact mul_le_mul_of_nonpos_left h (by nlinarith [sq_nonneg z])
  obtain ⟨hP,hu⟩ := gauss_int u z hz
  obtain ⟨hQ,hv⟩ := gauss_int v z hz
  obtain ⟨hR,hm⟩ := gauss_int m z hz
  have hd : Integrable (fun y => |P y - Q y|/2) volume := (hP.sub hQ).abs.div_const _
  have hg := integral_mono (hd.add (hR.const_mul (2*δ)))
    ((hP.add hQ).const_mul ((1+δ)/2)) ha
  simp only [Pi.add_apply] at hg
  rw [integral_add hd (hR.const_mul _), integral_const_mul, hm, integral_const_mul,
    integral_add hP hQ, hu,hv] at hg
  rw [← ofReal_integral_eq_lintegral_ofReal hd (ae_of_all _ (fun y => by
    change 0 ≤ |P y-Q y|/2
    positivity))]
  apply ENNReal.ofReal_le_ofReal
  change (∫ y, |P y-Q y|/2) ≤ 1-δ
  linarith only [hg]

end SqueezeSense
end

-- WalshLocal
section
namespace SqueezeSense

variable {t : ℕ}

theorem walshSign_product (x s : Fin t → Bool) :
    walshSign x s = ∏ i, if s i then sgn (x i) else 1 := by
  have he (i : Fin t) : (if s i then sgn (x i) else 1) = (if x i && s i then (-1 : ℝ) else 1) := by
    cases s i <;> simp [sgn]
  simp_rw [he]
  rw [← Finset.prod_filter, Finset.prod_const]
  change walshSign x s = (-1 : ℝ) ^ dotNat x s
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (dotNat x s) with h | h <;> simp [walshSign, dotOdd, h]

theorem walsh_cancel (s : Fin t → Bool) (hs : s ≠ zeroStr t) :
    ∑ x, walshSign x s = 0 := by
  simp_rw [walshSign_product]
  rw [← Fintype.prod_sum (κ := fun _ : Fin t => Bool) (fun i x => if s i then sgn x else 1)]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hs
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  cases h : s i <;> simp [h, sgn, zeroStr] at hi ⊢

theorem walsh_zero (x : Fin t → Bool) : walshSign x (zeroStr t) = 1 := by
  simp [walshSign_product, zeroStr]

theorem parity_weighted_sum (f : (Fin t → Bool) → ℝ) (s : Fin t → Bool) (b : Bool) :
    (∑ x ∈ Finset.univ.filter (fun x => dotOdd x s = b), f x) =
      ((∑ x, f x) + sgn b * (∑ x, walshSign x s * f x)) / 2 := by
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases b <;> cases h : dotOdd x s <;> simp [sgn, walshSign, h]

theorem parity_card_real (s : Fin t → Bool) (hs : s ≠ zeroStr t) (b : Bool) :
    ((Finset.univ.filter (fun x => dotOdd x s = b)).card : ℝ) = 2 ^ t / 2 := by
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, walsh_cancel s hs, mul_zero,
    add_zero] using parity_weighted_sum (fun _ => 1) s b

theorem avgParityClass_eq {X : Type} (p : (Fin t → Bool) → X → ℝ) (y : X)
    (s : Fin t → Bool) (hs : s ≠ zeroStr t) (b : Bool) :
    avgParityClass p s b y = avgAll (fun x => p x y) + sgn b * walsh p s y := by
  rw [avgParityClass, parity_card_real s hs b, parity_weighted_sum (fun x => p x y), walsh, avgAll, avgAll]
  ring

theorem sum_nonzero_walsh (g : (Fin t → Bool) → ℝ) :
    (∑ s, g s) = g (zeroStr t) + ∑ s ∈ nonzeroStrs t, g s := by
  classical
  have he : nonzeroStrs t = Finset.univ.erase (zeroStr t) := by ext; simp [nonzeroStrs]
  rw [he]
  exact (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm

theorem localF_eq_avgWalsh {X : Type} (p : (Fin t → Bool) → X → ℝ) (y : X)
    (hn : ∀ x, 0 ≤ p x y) :
    localF p y = avgAll (fun s => |walsh p s y|) := by
  have h0 : |walsh p (zeroStr t) y| = avgAll (fun x => p x y) := by
    simp only [walsh, walsh_zero, one_mul]
    exact abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun i _ => hn i) (by positivity))
  have he (s : Fin t → Bool) (hs : s ∈ nonzeroStrs t) :
      1 / 2 * |avgParityClass p s true y - avgParityClass p s false y| = |walsh p s y| := by
    have hne := (Finset.mem_filter.mp hs).2
    rw [avgParityClass_eq p y s hne, avgParityClass_eq p y s hne]
    generalize walsh p s y = u
    generalize avgAll (fun x => p x y) = a
    rw [show a + sgn true * u - (a + sgn false * u) = (-2 : ℝ) * u by simp [sgn]; ring,
      abs_mul]
    norm_num
    ring
  have hsum := Finset.sum_congr (s₁ := nonzeroStrs t) rfl he
  unfold localF avgNonzeroR
  rw [hsum]
  conv_rhs => rw [avgAll, sum_nonzero_walsh, h0]
  by_cases ht : t = 0
  · subst t
    have hempty : nonzeroStrs 0 = ∅ := by
      ext s
      have he' : s = zeroStr 0 := funext fun i => Fin.elim0 i
      simp [nonzeroStrs, he']
    simp [hempty]
  · have hne : (2 : ℝ)^t - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ (by norm_num) ht).ne'
    field_simp

end SqueezeSense
end

-- CoeffPair
section
open MeasureTheory

namespace SqueezeSense
namespace WalshPair

variable {t : ℕ}

def flip (i : Fin t) : (Fin t → Bool) ≃ (Fin t → Bool) where
  toFun x := fun j => if j = i then !(x j) else x j
  invFun x := fun j => if j = i then !(x j) else x j
  left_inv x := by funext j; by_cases h : j = i <;> simp [h]
  right_inv x := by funext j; by_cases h : j = i <;> simp [h]

@[simp] lemma flip_eq (i : Fin t) (x : Fin t → Bool) : flip i x i = !(x i) := by simp [flip]
lemma flip_ne {i j : Fin t} (x : Fin t → Bool) (h : j ≠ i) : flip i x j = x j := by simp [flip,h]

lemma sign_flip (s : Fin t → Bool) (i : Fin t) (hi : s i = true) (x : Fin t → Bool) :
    walshSign (flip i x) s = -walshSign x s := by
  simp only [walshSign_product]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), ← Finset.prod_erase_mul _
    (fun j => if s j then sgn (x j) else 1) (Finset.mem_univ i)]
  have he := Finset.prod_congr (s₁ := Finset.univ.erase i) (s₂ := Finset.univ.erase i)
    (f := fun j => if s j then sgn (flip i x j) else 1)
    (g := fun j => if s j then sgn (x j) else 1) rfl
    (fun j hj => by rw [flip_ne x (Finset.mem_erase.mp hj).1])
  rw [he, flip_eq]
  cases hx : x i <;> simp [hi, sgn]

lemma paired_bound (s : Fin t → Bool) (i : Fin t) (hi : s i = true)
    (f : (Fin t → Bool) → E2 → ℝ) (y : E2) :
    |walsh f s y| ≤ avgAll (fun x => |f x y - f (flip i x) y| / 2) := by
  have he (x : Fin t → Bool) :
      walshSign x s * f x y + walshSign (flip i x) s * f (flip i x) y =
      walshSign x s * (f x y - f (flip i x) y) := by rw [sign_flip s i hi x]; ring
  have hu : ∑ x, walshSign x s * f x y =
      (∑ x, walshSign x s * (f x y - f (flip i x) y)) / 2 := by
    simp_rw [← he, Finset.sum_add_distrib]
    rw [Equiv.sum_comp (flip i) (fun x => walshSign x s * f x y)]
    ring
  unfold walsh avgAll
  rw [hu, abs_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos (by positivity : (0:ℝ) < 2^t), ← Finset.sum_div]
  refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by norm_num)) (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl ?_))
  intro x _
  rw [abs_mul, show |walshSign x s| = 1 by unfold walshSign; split <;> norm_num, one_mul]

theorem paired_l1 (s : Fin t → Bool) (i : Fin t) (hi : s i = true)
    (f : (Fin t → Bool) → E2 → ℝ) (hf : ∀ x, Measurable (f x)) (C : ENNReal)
    (hC : ∀ x, (∫⁻ y, ENNReal.ofReal (|f x y - f (flip i x) y| / 2)) ≤ C) :
    eLpNorm (walsh f s) 1 volume ≤ C := by
  rw [eLpNorm_one_eq_lintegral_enorm]
  simp_rw [Real.enorm_eq_ofReal_abs]
  refine le_trans (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (paired_bound s i hi f y)) ?_
  unfold avgAll
  have hpos (y : E2) (x : Fin t → Bool) (_ : x ∈ Finset.univ) : 0 ≤ |f x y - f (flip i x) y| / 2 := by positivity
  simp_rw [ENNReal.ofReal_div_of_pos (by positivity : (0:ℝ) < 2^t),
    ENNReal.ofReal_sum_of_nonneg (hpos _), ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul]
  rw [lintegral_const_mul' _ _ (by simp),
    lintegral_finsetSum (f := fun x y => ENNReal.ofReal (|f x y - f (flip i x) y| / 2)) _ (fun x _ => (((hf x).sub (hf (flip i x))).abs.div_const 2).ennreal_ofReal)]
  refine le_trans (mul_le_mul_right (Finset.sum_le_sum fun x _ => hC x) _) ?_
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by finiteness), one_mul]

theorem flip_diff {M : Type} [AddCommGroup M] (i : Fin t) (x : Fin t → Bool)
    (g : Fin t → Bool → M) :
    (∑ j, g j (x j)) - (∑ j, g j (flip i x j)) = g i (x i) - g i (!(x i)) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_univ _), flip_eq]
  intro j _ hj
  rw [flip_ne x hj, sub_self]

end WalshPair
end SqueezeSense
end

-- HTUniform
section
open MeasureTheory

namespace SqueezeSense
namespace WalshPair

variable {r : ℕ}

theorem sign_all (x : Fin r → Bool) : walshSign x (fun _ => true) = (-1:ℝ) ^ hw x := by
  rw [walshSign_product]
  simp only [if_true, sgn, ← Finset.prod_filter, Finset.prod_const, hw]

noncomputable def ht_center (w : Fin r → E2) (x : Fin r → Bool) (β : Fin r → ℝ) : E2 :=
  ∑ j, (sgn (x j) * β j) • w j

noncomputable def ht_dens (z : ℝ) (w : Fin r → E2) (x : Fin r → Bool) (y : E2) (β : Fin r → ℝ) : ℝ :=
  g2 (ht_center w x β) (vz z) y

noncomputable def ht_mixture (z : ℝ) (w : Fin r → E2) (x : Fin r → Bool) (y : E2) : ℝ :=
  ∫ β, ht_dens z w x y β ∂(ampBox r)

lemma br_eq_walsh (z : ℝ) (w : Fin r → E2) :
    Br z r w = walsh (ht_mixture z w) (fun _ => true) := by
  funext y
  simp only [Br, walsh, ht_mixture, ht_dens, ht_center, sign_all]

lemma ht_dens_cont (z : ℝ) (w : Fin r → E2) (x : Fin r → Bool) :
    Continuous (Function.uncurry (ht_dens z w x)) := by
  unfold Function.uncurry ht_dens g2 ht_center
  fun_prop

lemma ht_dens_int (z : ℝ) (w : Fin r → E2) (x : Fin r → Bool) (y : E2) :
    Integrable (ht_dens z w x y) (ampBox r) := by
  have : IsProbabilityMeasure (ampBox r) := by unfold ampBox; infer_instance
  have hc : Continuous (ht_dens z w x y) := by unfold ht_dens g2 ht_center; fun_prop
  apply Integrable.of_bound hc.aestronglyMeasurable (2 * Real.pi * vz z)⁻¹
  refine ae_of_all _ fun β => ?_
  have hn : 0 ≤ ht_dens z w x y β := by unfold ht_dens g2 vz; positivity
  rw [Real.norm_of_nonneg hn, ht_dens, g2]
  exact mul_le_of_le_one_right (by unfold vz; positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by unfold vz; positivity)))

lemma ht_flip_sq (w : Fin r → E2) (hw : ∀ j, ‖w j‖ ≤ 1) (i : Fin r) (x : Fin r → Bool)
    (β : Fin r → ℝ) (hβ : β i ∈ Set.Icc (1/2:ℝ) (3/2)) :
    ‖ht_center w x β - ht_center w (flip i x) β‖^2 ≤ 9 := by
  unfold ht_center
  rw [flip_diff i x (fun j b => (sgn b * β j) • w j), ← sub_smul,
    norm_smul, Real.norm_eq_abs]
  have hle : |sgn (x i) * β i - sgn (!(x i)) * β i| ≤ 3 := by
    cases hx : x i <;> simp [sgn,abs_le] <;> constructor <;> linarith [hβ.1,hβ.2]
  exact (pow_le_pow_left₀ (by positivity) (mul_le_mul hle (hw i) (norm_nonneg _) (by norm_num)) 2).trans (by norm_num)

lemma ht_pair_int (z : ℝ) (hz : 1 ≤ z) (w : Fin r → E2) (hw : ∀ j, ‖w j‖ ≤ 1)
    (i : Fin r) (x : Fin r → Bool) :
    (∫⁻ y, ENNReal.ofReal (|ht_mixture z w x y - ht_mixture z w (flip i x) y|/2)) ≤
      ENNReal.ofReal (1 - Real.exp (-(5 / 2) * z^2 * 9) / 2) := by
  have : IsProbabilityMeasure (ampBox r) := by unfold ampBox; infer_instance
  let d := fun y β => |ht_dens z w x y β - ht_dens z w (flip i x) y β|/2
  have hdc : Continuous (Function.uncurry d) := by
    exact ((ht_dens_cont z w x).sub (ht_dens_cont z w (flip i x))).abs.div_const 2
  have hi (y : E2) : Integrable (d y) (ampBox r) :=
    ((ht_dens_int z w x y).sub (ht_dens_int z w (flip i x) y)).abs.div_const 2
  have he (y : E2) :
      ENNReal.ofReal (|ht_mixture z w x y - ht_mixture z w (flip i x) y|/2) ≤
        ∫⁻ β, ENNReal.ofReal (d y β) ∂(ampBox r) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi y) (ae_of_all _ fun β => by
      change 0 ≤ d y β
      unfold d
      positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold ht_mixture d
    rw [← integral_sub (ht_dens_int z w x y) (ht_dens_int z w (flip i x) y), integral_div]
    exact div_le_div_of_nonneg_right abs_integral_le_integral_abs (by norm_num)
  refine (lintegral_mono he).trans ?_
  rw [lintegral_lintegral_swap (f := fun y β => ENNReal.ofReal (d y β)) hdc.measurable.ennreal_ofReal.aemeasurable]
  have hb : ∀ᵐ β ∂(ampBox r), β i ∈ Set.Icc (1/2:ℝ) (3/2) := by
    have hu : ∀ᵐ b ∂(ampLaw : Measure ℝ), b ∈ Set.Icc (1/2:ℝ) (3/2) :=
      ae_restrict_mem measurableSet_Icc
    exact (measurePreserving_eval (fun _ : Fin r => (ampLaw : Measure ℝ)) i).quasiMeasurePreserving.ae hu
  apply le_trans (b := ∫⁻ _β, ENNReal.ofReal (1 - Real.exp (-(5 / 2) * z^2 * 9) / 2) ∂(ampBox r))
  · apply lintegral_mono_ae
    filter_upwards [hb] with β hβ
    exact gauss_pair_l1 z hz _ _ 9 (ht_flip_sq w hw i x β hβ)
  · simp

end WalshPair

open WalshPair in
theorem ht_uniform : L43 := by
  intro z hz r w hw hr
  have : IsProbabilityMeasure (ampBox r) := by unfold ampBox; infer_instance
  rw [br_eq_walsh]
  let i : Fin r := ⟨0, hr⟩
  refine paired_l1 (fun _ => true) i rfl _ (fun x => ?_) _ (fun x => ?_)
  · exact ((ht_dens_cont z w x).stronglyMeasurable.integral_prod_right (ν := ampBox r)).measurable
  · refine (ht_pair_int z hz w hw i x).trans (ENNReal.ofReal_le_ofReal (le_trans ?_ (Real.add_one_le_exp _)))
    rw [show -(5/2:ℝ)*z^2*9 = -45*z^2/2 by ring]
    linarith [Real.exp_pos (-45*z^2/2)]

end SqueezeSense
end


open MeasureTheory ProbabilityTheory SqueezeSense

theorem solution (z : ℝ) (hz : 1 ≤ z) (r : ℕ) (w : Fin r → E2) (hw' : ∀ j, ‖w j‖ ≤ 1) (hr : 2 ≤ r) :
    eLpNorm (Br z r w) 1 volume ≤
      ENNReal.ofReal (3 * z * r * (0.91 : ℝ) ^ r + Real.exp (-(r : ℝ) ^ 2 / 2)) := by
  exact (large_ht (ht_uniform) (fun z hz r w => br_l2_of_fourier z hz r w (br_integrable z hz r w) (br_continuous z hz r w) (br_fourier_bound sine_amp z hz r w))) z hz r w hw' hr
