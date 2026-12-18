-- Prove2me | solution 1 for SelectionBiasReg.theorem_5_3
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T07:16:42.638218+00:00
-- url     : https://prove2.me/submissions/e52efddd-7c06-4ab9-9bf4-8797cfb8d714

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_a5.hex_49.Def_SelectionBiasReg_Identification
import Definitions.hex_ff.hex_e8.Def_SelectionBiasReg_Classical

open MeasureTheory ProbabilityTheory SelectionBiasReg

private lemma phi_pos (t : ℝ) : 0 < Phi t := by
  rw [Phi, cdf_eq_real, Measure.real_def, ENNReal.toReal_pos_iff]
  refine ⟨?_, measure_lt_top _ _⟩
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, withDensity_apply _ measurableSet_Iic]
  have hsub : Set.Icc (t - 1) t ⊆ Set.Iic t := fun u hu => hu.2
  refine lt_of_lt_of_le ?_ (lintegral_mono_set hsub)
  let M : ℝ := max |t - 1| |t|
  have hM : ∀ u ∈ Set.Icc (t - 1) t,
      ENNReal.ofReal (gaussianPDFReal 0 1 M) ≤ ENNReal.ofReal (gaussianPDFReal 0 1 u) := by
    intro u hu
    apply ENNReal.ofReal_le_ofReal
    simp only [gaussianPDFReal_def, NNReal.coe_one, sub_zero, mul_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp]
    have hu_abs : |u| ≤ M := by
      rw [abs_le]
      have h1 := abs_le.mp (le_max_left |t - 1| |t|)
      have h2 := abs_le.mp (le_max_right |t - 1| |t|)
      exact ⟨by linarith [hu.1, h1.1], by linarith [hu.2, h2.2]⟩
    have hsq : u ^ 2 ≤ M ^ 2 := by nlinarith [abs_nonneg u, sq_abs u, sq_abs M]
    linarith
  have hpos_c : 0 < gaussianPDFReal 0 1 M := gaussianPDFReal_pos 0 1 M (by norm_num)
  calc 0 < ENNReal.ofReal (gaussianPDFReal 0 1 M) * volume (Set.Icc (t - 1) t) := by
        rw [Real.volume_Icc, show t - (t - 1) = 1 by ring, ENNReal.ofReal_one, mul_one,
            ENNReal.ofReal_pos]
        exact hpos_c
    _ = ∫⁻ _ in Set.Icc (t - 1) t, ENNReal.ofReal (gaussianPDFReal 0 1 M) ∂volume :=
        (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ u in Set.Icc (t - 1) t, ENNReal.ofReal (gaussianPDFReal 0 1 u) ∂volume :=
        setLIntegral_mono' measurableSet_Icc hM

private lemma phi_le_exp_of_le_neg_one {t : ℝ} (ht : t ≤ -1) :
    Phi t ≤ Real.exp (-t ^ 2 / 2) := by
  rw [Phi, cdf_eq_real, Measure.real_def, gaussianReal_of_var_ne_zero _ one_ne_zero,
      withDensity_apply _ measurableSet_Iic]
  have h_pt : ∀ u ∈ Set.Iic t,
      ENNReal.ofReal (gaussianPDFReal 0 1 u) ≤
        ENNReal.ofReal (Real.exp (-t ^ 2 / 2) * Real.exp (u - t)) := by
    intro u hu
    apply ENNReal.ofReal_le_ofReal
    simp only [gaussianPDFReal_def, NNReal.coe_one, sub_zero, mul_one]
    have hpi : (√(2 * Real.pi))⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]
      right
      rw [Real.one_le_sqrt]
      linarith [Real.two_le_pi]
    have hexp : Real.exp (-u ^ 2 / 2) ≤ Real.exp (-t ^ 2 / 2) * Real.exp (u - t) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have hsq : u ^ 2 / 2 ≥ t ^ 2 / 2 + (t - u) := by
        have hut : u - t ≤ 0 := sub_nonpos.mpr hu
        have h1 : (u - t) ^ 2 / 2 ≥ 0 := by positivity
        have h2 : t * (u - t) ≥ (-1) * (u - t) := mul_le_mul_of_nonpos_right ht hut
        nlinarith
      linarith
    calc (√(2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2)
        ≤ 1 * Real.exp (-u ^ 2 / 2) := mul_le_mul_of_nonneg_right hpi (Real.exp_pos _).le
      _ = Real.exp (-u ^ 2 / 2) := one_mul _
      _ ≤ Real.exp (-t ^ 2 / 2) * Real.exp (u - t) := hexp
  have h_int_exp : ∫⁻ u in Set.Iic t, ENNReal.ofReal (Real.exp (u - t)) ∂volume = 1 := by
    have him : Set.Iic t = (fun u : ℝ => u - t) ⁻¹' Set.Iic (0 : ℝ) := by
      ext u; simp
    rw [← lintegral_indicator measurableSet_Iic, him]
    have hind : ∀ u, ((fun u => u - t) ⁻¹' Set.Iic (0 : ℝ)).indicator (fun u => ENNReal.ofReal (Real.exp (u - t))) u =
        (Set.Iic (0 : ℝ)).indicator (fun s => ENNReal.ofReal (Real.exp s)) (u - t) := by
      intro u; simp [Set.indicator_apply]
    simp_rw [hind, lintegral_sub_right_eq_self _ t, lintegral_indicator measurableSet_Iic]
    have h_bochner : IntegrableOn Real.exp (Set.Iic (0 : ℝ)) volume :=
      integrableOn_exp_Iic 0
    have h_val : ∫ s in Set.Iic (0 : ℝ), Real.exp s ∂volume = 1 :=
      integral_exp_Iic_zero
    rw [← ofReal_integral_eq_lintegral_ofReal h_bochner (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le),
        h_val, ENNReal.ofReal_one]
  have h_le : ∫⁻ u in Set.Iic t, ENNReal.ofReal (gaussianPDFReal 0 1 u) ∂volume ≤
      ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) := by
    calc ∫⁻ u in Set.Iic t, ENNReal.ofReal (gaussianPDFReal 0 1 u) ∂volume
        ≤ ∫⁻ u in Set.Iic t, ENNReal.ofReal (Real.exp (-t ^ 2 / 2) * Real.exp (u - t)) ∂volume :=
          setLIntegral_mono' measurableSet_Iic h_pt
      _ = ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) *
            ∫⁻ u in Set.Iic t, ENNReal.ofReal (Real.exp (u - t)) ∂volume := by
          have h_eq : ∀ u ∈ Set.Iic t, ENNReal.ofReal (Real.exp (-t ^ 2 / 2) * Real.exp (u - t)) =
              ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) * ENNReal.ofReal (Real.exp (u - t)) :=
            fun u _ => ENNReal.ofReal_mul (Real.exp_pos _).le
          rw [setLIntegral_congr_fun measurableSet_Iic h_eq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) := by rw [h_int_exp, mul_one]
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le h_le

private lemma quad_ratio_tendsto_abs {y : ℕ → ℝ} (hy : Filter.Tendsto (fun n => |y n|) Filter.atTop Filter.atTop)
    {μ τ : ℝ} (hτ : 0 < τ) :
    Filter.Tendsto (fun n => (y n - μ) ^ 2 / (2 * τ ^ 2 * y n ^ 2))
      Filter.atTop (nhds (1 / (2 * τ ^ 2))) := by
  have hy_ne : ∀ᶠ n in Filter.atTop, y n ≠ 0 := by
    filter_upwards [hy.eventually_ge_atTop 1] with n hn
    intro h0; rw [h0, abs_zero] at hn; linarith
  have heq : ∀ᶠ n in Filter.atTop, (y n - μ) ^ 2 / (2 * τ ^ 2 * y n ^ 2) =
      1 / (2 * τ ^ 2) - μ / (τ ^ 2 * y n) + μ ^ 2 / (2 * τ ^ 2 * y n ^ 2) := by
    filter_upwards [hy_ne] with n hyn0
    field_simp; ring
  refine Filter.Tendsto.congr' (Filter.EventuallyEq.symm heq) ?_
  have hy2 : Filter.Tendsto (fun n => y n ^ 2) Filter.atTop Filter.atTop := by
    have : (fun n => y n ^ 2) = (fun n => |y n| ^ 2) := by ext n; rw [sq_abs]
    rw [this]
    exact (Filter.tendsto_pow_atTop (by norm_num)).comp hy
  have hnorm_div : ∀ c : ℝ, Filter.Tendsto (fun n => c / y n) Filter.atTop (nhds 0) := by
    intro c
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h_abs : (fun n => ‖c / y n‖) = (fun n => |c| / |y n|) := by
      ext n; simp [Real.norm_eq_abs]
    rw [h_abs]
    exact tendsto_const_nhds.div_atTop hy
  have ha : Filter.Tendsto (fun n => μ / (τ ^ 2 * y n)) Filter.atTop (nhds 0) := by
    have : (fun n => μ / (τ ^ 2 * y n)) = (fun n => (μ / τ ^ 2) / y n) := by
      ext n; ring
    rw [this]
    exact hnorm_div (μ / τ ^ 2)
  have hb : Filter.Tendsto (fun n => μ ^ 2 / (2 * τ ^ 2 * y n ^ 2)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop (by positivity) hy2)
  simpa using (tendsto_const_nhds.sub ha).add hb

private lemma quad_asymp_contradiction {a₁ b₁ μ₁ τ₁ a₂ b₂ μ₂ τ₂ : ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hμ : μ₁ ≠ μ₂)
    (hy : ∀ n : ℕ, ∃ y ≥ (n : ℝ),
      Phi (a₁ + b₁ * y) * gaussDensity τ₁ (y - μ₁) =
        Phi (a₂ + b₂ * y) * gaussDensity τ₂ (y - μ₂)) : False := by
  choose y hy_ge hy_eq using hy
  have hy_top : Filter.Tendsto y Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono hy_ge tendsto_natCast_atTop_atTop
  have hphi_lim : ∀ (a b : ℝ), 0 ≤ b →
      ∃ L > 0, Filter.Tendsto (fun n => Phi (a + b * y n)) Filter.atTop (nhds L) := by
    intro a b hb
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · refine ⟨Phi a, phi_pos a, ?_⟩
      simp
    · refine ⟨1, zero_lt_one, ?_⟩
      refine (tendsto_cdf_atTop (gaussianReal 0 1)).comp ?_
      exact tendsto_const_nhds.add_atTop (Filter.Tendsto.const_mul_atTop hb_pos hy_top)
  rcases hphi_lim a₁ b₁ hb₁ with ⟨L₁, hL₁, hlim₁⟩
  rcases hphi_lim a₂ b₂ hb₂ with ⟨L₂, hL₂, hlim₂⟩
  have hratio_lim : Filter.Tendsto
      (fun n => gaussDensity τ₁ (y n - μ₁) / gaussDensity τ₂ (y n - μ₂))
      Filter.atTop (nhds (L₂ / L₁)) := by
    have h_eq_fn : (fun n => gaussDensity τ₁ (y n - μ₁) / gaussDensity τ₂ (y n - μ₂)) =
        (fun n => Phi (a₂ + b₂ * y n) / Phi (a₁ + b₁ * y n)) := by
      ext n
      have hp1 : Phi (a₁ + b₁ * y n) ≠ 0 := (phi_pos _).ne'
      have hg2 : gaussDensity τ₂ (y n - μ₂) ≠ 0 :=
        (gaussianPDFReal_pos 0 (Real.toNNReal (τ₂ ^ 2)) (y n - μ₂)
          (ne_of_gt (Real.toNNReal_pos.mpr (pow_pos hτ₂ 2)))).ne'
      rw [div_eq_div_iff hg2 hp1]
      linarith [hy_eq n]
    rw [h_eq_fn]
    exact hlim₂.div hlim₁ hL₁.ne'
  have hlog_lim : Filter.Tendsto
      (fun n => Real.log (gaussDensity τ₁ (y n - μ₁) / gaussDensity τ₂ (y n - μ₂)))
      Filter.atTop (nhds (Real.log (L₂ / L₁))) :=
    (Real.continuousAt_log (div_pos hL₂ hL₁).ne').tendsto.comp hratio_lim
  let c₁ : ℝ := (√(2 * Real.pi * (τ₁ ^ 2)))⁻¹
  let c₂ : ℝ := (√(2 * Real.pi * (τ₂ ^ 2)))⁻¹
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  let A : ℝ := 1 / (2 * τ₂ ^ 2) - 1 / (2 * τ₁ ^ 2)
  let B : ℝ := μ₁ / τ₁ ^ 2 - μ₂ / τ₂ ^ 2
  let C : ℝ := Real.log (c₁ / c₂) + μ₂ ^ 2 / (2 * τ₂ ^ 2) - μ₁ ^ 2 / (2 * τ₁ ^ 2)
  have hlog_eq : ∀ n, Real.log (gaussDensity τ₁ (y n - μ₁) / gaussDensity τ₂ (y n - μ₂)) =
      C + A * (y n) ^ 2 + B * y n := by
    intro n
    have hd1 : gaussDensity τ₁ (y n - μ₁) = c₁ * Real.exp (-(y n - μ₁) ^ 2 / (2 * τ₁ ^ 2)) := by
      simp [gaussDensity, gaussianPDFReal_def, Real.coe_toNNReal _ (sq_nonneg τ₁), c₁]
    have hd2 : gaussDensity τ₂ (y n - μ₂) = c₂ * Real.exp (-(y n - μ₂) ^ 2 / (2 * τ₂ ^ 2)) := by
      simp [gaussDensity, gaussianPDFReal_def, Real.coe_toNNReal _ (sq_nonneg τ₂), c₂]
    rw [hd1, hd2, show c₁ * Real.exp (-(y n - μ₁) ^ 2 / (2 * τ₁ ^ 2)) /
        (c₂ * Real.exp (-(y n - μ₂) ^ 2 / (2 * τ₂ ^ 2))) =
        (c₁ / c₂) * Real.exp (-(y n - μ₁) ^ 2 / (2 * τ₁ ^ 2) - (-(y n - μ₂) ^ 2 / (2 * τ₂ ^ 2))) by
      rw [Real.exp_sub]; ring]
    rw [Real.log_mul (div_pos hc₁ hc₂).ne' (Real.exp_pos _).ne', Real.log_exp]
    dsimp [A, B, C]
    field_simp
    ring
  simp_rw [hlog_eq] at hlog_lim
  have hA : A = 0 := by
    have hdiv2 : Filter.Tendsto (fun n => (C + A * y n ^ 2 + B * y n) / y n ^ 2)
        Filter.atTop (nhds 0) :=
      hlog_lim.div_atTop ((Filter.tendsto_pow_atTop (by norm_num)).comp hy_top)
    have hdiv_eq : ∀ᶠ n in Filter.atTop,
        (C + A * y n ^ 2 + B * y n) / y n ^ 2 = C / y n ^ 2 + B / y n + A := by
      filter_upwards [hy_top.eventually_ge_atTop 1] with n hn
      have hyn0 : y n ≠ 0 := by linarith
      field_simp; ring
    have hdiv2' := hdiv2.congr' hdiv_eq
    have hC0 : Filter.Tendsto (fun n => C / y n ^ 2) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop ((Filter.tendsto_pow_atTop (by norm_num)).comp hy_top)
    have hB0 : Filter.Tendsto (fun n => B / y n) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hy_top
    have hlimA : Filter.Tendsto (fun _ : ℕ => A) Filter.atTop (nhds 0) := by
      have h_sub := (hdiv2'.sub hC0).sub hB0
      have h_eqA : (fun n => C / y n ^ 2 + B / y n + A - C / y n ^ 2 - B / y n) = (fun _ : ℕ => A) := by
        ext n; ring
      rw [← h_eqA]
      simpa only [sub_zero] using h_sub
    exact tendsto_nhds_unique tendsto_const_nhds hlimA
  have hτ_eq : τ₁ = τ₂ := by
    have hsq : τ₁ ^ 2 = τ₂ ^ 2 := by
      have h1 : 1 / (2 * τ₂ ^ 2) = 1 / (2 * τ₁ ^ 2) := sub_eq_zero.mp hA
      field_simp at h1
      linarith
    nlinarith [sq_nonneg (τ₁ - τ₂)]
  have hB : B = 0 := by
    have hdiv1 : Filter.Tendsto (fun n => (C + A * y n ^ 2 + B * y n) / y n)
        Filter.atTop (nhds 0) :=
      hlog_lim.div_atTop hy_top
    have hdiv_eq : ∀ᶠ n in Filter.atTop,
        (C + A * y n ^ 2 + B * y n) / y n = C / y n + B := by
      filter_upwards [hy_top.eventually_ge_atTop 1] with n hn
      have hyn0 : y n ≠ 0 := by linarith
      rw [hA, zero_mul, add_zero]
      field_simp
    have hdiv1' := hdiv1.congr' hdiv_eq
    have hC0 : Filter.Tendsto (fun n => C / y n) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hy_top
    have hlimB : Filter.Tendsto (fun _ : ℕ => B) Filter.atTop (nhds 0) := by
      have h_sub := hdiv1'.sub hC0
      have h_eqB : (fun n => C / y n + B - C / y n) = (fun _ : ℕ => B) := by ext n; ring
      rw [← h_eqB]
      simpa only [sub_zero] using h_sub
    exact tendsto_nhds_unique tendsto_const_nhds hlimB
  apply hμ
  dsimp [B] at hB
  rw [hτ_eq] at hB
  have hsub : (μ₁ - μ₂) / τ₂ ^ 2 = 0 := by linarith [show (μ₁ - μ₂) / τ₂ ^ 2 = μ₁ / τ₂ ^ 2 - μ₂ / τ₂ ^ 2 by ring]
  rcases div_eq_zero_iff.mp hsub with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h (pow_ne_zero 2 hτ₂.ne')

private lemma opp_sign_contradiction {a₁ b₁ μ₁ τ₁ a₂ b₂ μ₂ τ₂ : ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hb₁ : 0 < b₁) (hb₂ : b₂ < 0)
    (hy_pos : ∀ n : ℕ, ∃ y ≥ (n : ℝ),
      Phi (a₁ + b₁ * y) * gaussDensity τ₁ (y - μ₁) =
        Phi (a₂ + b₂ * y) * gaussDensity τ₂ (y - μ₂))
    (hy_neg : ∀ n : ℕ, ∃ y ≤ -(n : ℝ),
      Phi (a₁ + b₁ * y) * gaussDensity τ₁ (y - μ₁) =
        Phi (a₂ + b₂ * y) * gaussDensity τ₂ (y - μ₂)) : False := by
  choose yp hyp_ge hyp_eq using hy_pos
  choose yn hyn_le hyn_eq using hy_neg
  have hyp_top : Filter.Tendsto yp Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono hyp_ge tendsto_natCast_atTop_atTop
  have hyn_bot : Filter.Tendsto yn Filter.atTop Filter.atBot :=
    Filter.tendsto_atBot_mono hyn_le (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hyp_abs : Filter.Tendsto (fun n => |yp n|) Filter.atTop Filter.atTop :=
    Filter.tendsto_abs_atTop_atTop.comp hyp_top
  have hyn_abs : Filter.Tendsto (fun n => |yn n|) Filter.atTop Filter.atTop :=
    Filter.tendsto_abs_atBot_atTop.comp hyn_bot
  let c₁ : ℝ := (√(2 * Real.pi * τ₁ ^ 2))⁻¹
  let c₂ : ℝ := (√(2 * Real.pi * τ₂ ^ 2))⁻¹
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  -- 1) As yp → +∞
  have h_upper_τ1 : -(1 / (2 * τ₁ ^ 2)) ≤ -(b₂ ^ 2 / 2) - 1 / (2 * τ₂ ^ 2) := by
    have h1 : ∀ᶠ n in Filter.atTop, (1 / 2 : ℝ) ≤ Phi (a₁ + b₁ * yp n) := by
      have ht : Filter.Tendsto (fun n => Phi (a₁ + b₁ * yp n)) Filter.atTop (nhds 1) :=
        (tendsto_cdf_atTop (gaussianReal 0 1)).comp
          (tendsto_const_nhds.add_atTop (Filter.Tendsto.const_mul_atTop hb₁ hyp_top))
      exact ht.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    have h2 : ∀ᶠ n in Filter.atTop, a₂ + b₂ * yp n ≤ -1 := by
      have ht : Filter.Tendsto (fun n => a₂ + b₂ * yp n) Filter.atTop Filter.atBot :=
        tendsto_const_nhds.add_atBot (Filter.Tendsto.const_mul_atTop_of_neg hb₂ hyp_top)
      exact ht.eventually_le_atBot (-1)
    have h3 : ∀ᶠ n in Filter.atTop, 1 ≤ yp n := hyp_top.eventually_ge_atTop 1
    have h_ineq : ∀ᶠ n in Filter.atTop,
        Real.log (c₁ / (2 * c₂)) / yp n ^ 2 - (yp n - μ₁) ^ 2 / (2 * τ₁ ^ 2 * yp n ^ 2) ≤
          -((a₂ + b₂ * yp n) ^ 2) / (2 * yp n ^ 2) - (yp n - μ₂) ^ 2 / (2 * τ₂ ^ 2 * yp n ^ 2) := by
      filter_upwards [h1, h2, h3] with n hn1 hn2 hn3
      have hphi2 := phi_le_exp_of_le_neg_one hn2
      have hd1 : gaussDensity τ₁ (yp n - μ₁) = c₁ * Real.exp (-(yp n - μ₁) ^ 2 / (2 * τ₁ ^ 2)) := by
        simp [gaussDensity, gaussianPDFReal_def, Real.coe_toNNReal _ (sq_nonneg τ₁), c₁]
      have hd2 : gaussDensity τ₂ (yp n - μ₂) = c₂ * Real.exp (-(yp n - μ₂) ^ 2 / (2 * τ₂ ^ 2)) := by
        simp [gaussDensity, gaussianPDFReal_def, Real.coe_toNNReal _ (sq_nonneg τ₂), c₂]
      have hle_prod : (1 / 2 : ℝ) * gaussDensity τ₁ (yp n - μ₁) ≤
          Real.exp (-(a₂ + b₂ * yp n) ^ 2 / 2) * gaussDensity τ₂ (yp n - μ₂) := by
        calc (1 / 2 : ℝ) * gaussDensity τ₁ (yp n - μ₁)
            ≤ Phi (a₁ + b₁ * yp n) * gaussDensity τ₁ (yp n - μ₁) :=
              mul_le_mul_of_nonneg_right hn1 (gaussianPDFReal_nonneg _ _ _)
          _ = Phi (a₂ + b₂ * yp n) * gaussDensity τ₂ (yp n - μ₂) := hyp_eq n
          _ ≤ Real.exp (-(a₂ + b₂ * yp n) ^ 2 / 2) * gaussDensity τ₂ (yp n - μ₂) :=
              mul_le_mul_of_nonneg_right hphi2 (gaussianPDFReal_nonneg _ _ _)
      rw [hd1, hd2] at hle_prod
      have hlog := Real.log_le_log (by positivity) hle_prod
      have hlhs_log : Real.log (1 / 2 * (c₁ * Real.exp (-(yp n - μ₁) ^ 2 / (2 * τ₁ ^ 2)))) =
          Real.log (1 / 2 * c₁) + -(yp n - μ₁) ^ 2 / (2 * τ₁ ^ 2) := by
        rw [← mul_assoc, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
      have hrhs_log : Real.log (Real.exp (-(a₂ + b₂ * yp n) ^ 2 / 2) *
            (c₂ * Real.exp (-(yp n - μ₂) ^ 2 / (2 * τ₂ ^ 2)))) =
          Real.log c₂ + -(a₂ + b₂ * yp n) ^ 2 / 2 + -(yp n - μ₂) ^ 2 / (2 * τ₂ ^ 2) := by
        rw [Real.log_mul (Real.exp_pos _).ne' (by positivity),
            Real.log_mul hc₂.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
        ring
      rw [hlhs_log, hrhs_log] at hlog
      have hy0 : 0 < yp n ^ 2 := by positivity
      have hdiv := div_le_div_of_nonneg_right hlog hy0.le
      have hlhs : (Real.log (1 / 2 * c₁) + -(yp n - μ₁) ^ 2 / (2 * τ₁ ^ 2)) / yp n ^ 2 -
          Real.log c₂ / yp n ^ 2 =
          Real.log (c₁ / (2 * c₂)) / yp n ^ 2 - (yp n - μ₁) ^ 2 / (2 * τ₁ ^ 2 * yp n ^ 2) := by
        rw [show c₁ / (2 * c₂) = (1 / 2 * c₁) / c₂ by ring, Real.log_div (by positivity) hc₂.ne']
        field_simp; ring
      have hrhs : (Real.log c₂ + -(a₂ + b₂ * yp n) ^ 2 / 2 + -(yp n - μ₂) ^ 2 / (2 * τ₂ ^ 2)) /
            yp n ^ 2 - Real.log c₂ / yp n ^ 2 =
          -((a₂ + b₂ * yp n) ^ 2) / (2 * yp n ^ 2) - (yp n - μ₂) ^ 2 / (2 * τ₂ ^ 2 * yp n ^ 2) := by
        field_simp; ring
      linarith
    have hL : Filter.Tendsto
        (fun n => Real.log (c₁ / (2 * c₂)) / yp n ^ 2 - (yp n - μ₁) ^ 2 / (2 * τ₁ ^ 2 * yp n ^ 2))
        Filter.atTop (nhds (-(1 / (2 * τ₁ ^ 2)))) := by
      have h0 : Filter.Tendsto (fun n => Real.log (c₁ / (2 * c₂)) / yp n ^ 2) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop ((Filter.tendsto_pow_atTop (by norm_num)).comp hyp_top)
      simpa using h0.sub (quad_ratio_tendsto_abs hyp_abs hτ₁)
    have hR : Filter.Tendsto
        (fun n => -((a₂ + b₂ * yp n) ^ 2) / (2 * yp n ^ 2) - (yp n - μ₂) ^ 2 / (2 * τ₂ ^ 2 * yp n ^ 2))
        Filter.atTop (nhds (-(b₂ ^ 2 / 2) - 1 / (2 * τ₂ ^ 2))) := by
      have ha : Filter.Tendsto (fun n => -((a₂ + b₂ * yp n) ^ 2) / (2 * yp n ^ 2))
          Filter.atTop (nhds (-(b₂ ^ 2 / 2))) := by
        have heq : ∀ᶠ n in Filter.atTop, -((a₂ + b₂ * yp n) ^ 2) / (2 * yp n ^ 2) =
            -(b₂ ^ 2 / 2) - a₂ * b₂ / yp n - a₂ ^ 2 / (2 * yp n ^ 2) := by
          filter_upwards [h3] with n hn
          have hyn0 : yp n ≠ 0 := by linarith
          field_simp; ring
        refine Filter.Tendsto.congr' (Filter.EventuallyEq.symm heq) ?_
        have h1' : Filter.Tendsto (fun n => a₂ * b₂ / yp n) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop hyp_top
        have h2' : Filter.Tendsto (fun n => a₂ ^ 2 / (2 * yp n ^ 2)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop (by positivity)
            ((Filter.tendsto_pow_atTop (by norm_num)).comp hyp_top))
        simpa using (tendsto_const_nhds.sub h1').sub h2'
      exact ha.sub (quad_ratio_tendsto_abs hyp_abs hτ₂)
    exact le_of_tendsto_of_tendsto hL hR h_ineq
  -- 2) As yn → -∞
  have h_upper_τ2 : -(1 / (2 * τ₂ ^ 2)) ≤ -(1 / (2 * τ₁ ^ 2)) := by
    have h1 : ∀ᶠ n in Filter.atTop, (1 / 2 : ℝ) ≤ Phi (a₂ + b₂ * yn n) := by
      have ht : Filter.Tendsto (fun n => Phi (a₂ + b₂ * yn n)) Filter.atTop (nhds 1) := by
        refine (tendsto_cdf_atTop (gaussianReal 0 1)).comp ?_
        have hmul : Filter.Tendsto (fun n => b₂ * yn n) Filter.atTop Filter.atTop := by
          have : (fun n => b₂ * yn n) = (fun n => (-b₂) * (-yn n)) := by ext n; ring
          rw [this]
          exact Filter.Tendsto.const_mul_atTop (neg_pos.mpr hb₂)
            (Filter.tendsto_neg_atBot_atTop.comp hyn_bot)
        exact tendsto_const_nhds.add_atTop hmul
      exact ht.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    have h3 : ∀ᶠ n in Filter.atTop, yn n ≤ -1 := hyn_bot.eventually_le_atBot (-1)
    have h_ineq : ∀ᶠ n in Filter.atTop,
        Real.log (c₂ / (2 * c₁)) / yn n ^ 2 - (yn n - μ₂) ^ 2 / (2 * τ₂ ^ 2 * yn n ^ 2) ≤
          -((yn n - μ₁) ^ 2) / (2 * τ₁ ^ 2 * yn n ^ 2) := by
      filter_upwards [h1, h3] with n hn1 hn3
      have hphi1 : Phi (a₁ + b₁ * yn n) ≤ 1 := cdf_le_one _ _
      have hd1 : gaussDensity τ₁ (yn n - μ₁) = c₁ * Real.exp (-(yn n - μ₁) ^ 2 / (2 * τ₁ ^ 2)) := by
        simp [gaussDensity, gaussianPDFReal_def, Real.coe_toNNReal _ (sq_nonneg τ₁), c₁]
      have hd2 : gaussDensity τ₂ (yn n - μ₂) = c₂ * Real.exp (-(yn n - μ₂) ^ 2 / (2 * τ₂ ^ 2)) := by
        simp [gaussDensity, gaussianPDFReal_def, Real.coe_toNNReal _ (sq_nonneg τ₂), c₂]
      have hle_prod : (1 / 2 : ℝ) * gaussDensity τ₂ (yn n - μ₂) ≤
          1 * gaussDensity τ₁ (yn n - μ₁) := by
        calc (1 / 2 : ℝ) * gaussDensity τ₂ (yn n - μ₂)
            ≤ Phi (a₂ + b₂ * yn n) * gaussDensity τ₂ (yn n - μ₂) :=
              mul_le_mul_of_nonneg_right hn1 (gaussianPDFReal_nonneg _ _ _)
          _ = Phi (a₁ + b₁ * yn n) * gaussDensity τ₁ (yn n - μ₁) := (hyn_eq n).symm
          _ ≤ 1 * gaussDensity τ₁ (yn n - μ₁) :=
              mul_le_mul_of_nonneg_right hphi1 (gaussianPDFReal_nonneg _ _ _)
      rw [hd1, hd2, one_mul] at hle_prod
      have hlog := Real.log_le_log (by positivity) hle_prod
      have hlhs_log : Real.log (1 / 2 * (c₂ * Real.exp (-(yn n - μ₂) ^ 2 / (2 * τ₂ ^ 2)))) =
          Real.log (1 / 2 * c₂) + -(yn n - μ₂) ^ 2 / (2 * τ₂ ^ 2) := by
        rw [← mul_assoc, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
      have hrhs_log : Real.log (c₁ * Real.exp (-(yn n - μ₁) ^ 2 / (2 * τ₁ ^ 2))) =
          Real.log c₁ + -(yn n - μ₁) ^ 2 / (2 * τ₁ ^ 2) := by
        rw [Real.log_mul hc₁.ne' (Real.exp_pos _).ne', Real.log_exp]
      rw [hlhs_log, hrhs_log] at hlog
      have hy0 : 0 < yn n ^ 2 := sq_pos_of_neg (by linarith)
      have hlhs : (Real.log (1 / 2 * c₂) + -(yn n - μ₂) ^ 2 / (2 * τ₂ ^ 2)) / yn n ^ 2 -
          Real.log c₁ / yn n ^ 2 =
          Real.log (c₂ / (2 * c₁)) / yn n ^ 2 - (yn n - μ₂) ^ 2 / (2 * τ₂ ^ 2 * yn n ^ 2) := by
        rw [show c₂ / (2 * c₁) = (1 / 2 * c₂) / c₁ by ring, Real.log_div (by positivity) hc₁.ne']
        field_simp; ring
      have hrhs : (Real.log c₁ + -(yn n - μ₁) ^ 2 / (2 * τ₁ ^ 2)) / yn n ^ 2 -
          Real.log c₁ / yn n ^ 2 =
          -((yn n - μ₁) ^ 2) / (2 * τ₁ ^ 2 * yn n ^ 2) := by
        field_simp; ring
      have hdiv' := div_le_div_of_nonneg_right hlog hy0.le
      linarith
    have hL : Filter.Tendsto
        (fun n => Real.log (c₂ / (2 * c₁)) / yn n ^ 2 - (yn n - μ₂) ^ 2 / (2 * τ₂ ^ 2 * yn n ^ 2))
        Filter.atTop (nhds (-(1 / (2 * τ₂ ^ 2)))) := by
      have hy2 : Filter.Tendsto (fun n => yn n ^ 2) Filter.atTop Filter.atTop := by
        have : (fun n => yn n ^ 2) = (fun n => |yn n| ^ 2) := by ext n; rw [sq_abs]
        rw [this]
        exact (Filter.tendsto_pow_atTop (by norm_num)).comp hyn_abs
      have h0 : Filter.Tendsto (fun n => Real.log (c₂ / (2 * c₁)) / yn n ^ 2) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hy2
      simpa using h0.sub (quad_ratio_tendsto_abs hyn_abs hτ₂)
    have hR : Filter.Tendsto
        (fun n => -((yn n - μ₁) ^ 2) / (2 * τ₁ ^ 2 * yn n ^ 2))
        Filter.atTop (nhds (-(1 / (2 * τ₁ ^ 2)))) := by
      have heq : (fun n => -((yn n - μ₁) ^ 2) / (2 * τ₁ ^ 2 * yn n ^ 2)) =
          (fun n => -((yn n - μ₁) ^ 2 / (2 * τ₁ ^ 2 * yn n ^ 2))) := by
        ext n; ring
      rw [heq]
      exact (quad_ratio_tendsto_abs hyn_abs hτ₁).neg
    exact le_of_tendsto_of_tendsto hL hR h_ineq
  nlinarith [sq_pos_of_neg hb₂]

theorem solution {d : ℕ} (DX : Measure (Rd d)) [IsProbabilityMeasure DX]
    (hsupp : (interior DX.support).Nonempty) :
    Condition1 (cartesian (linF d) (heckmanS d) {DX} gaussianQ) := by
  let _ := hsupp
  intro θ hθ θ' hθ' hD hpos hker
  rcases hθ with ⟨⟨w, hw⟩, ⟨v₁, w₁, ρ₁, σ₁, σ₁', hρ₁, hσ₁, hσ₁', hs₁⟩, hD₁, ⟨τ₁, hτ₁, hq₁⟩⟩
  rcases hθ' with ⟨⟨w', hw'⟩, ⟨v₂, w₂, ρ₂, σ₂, σ₂', hρ₂, hσ₂, hσ₂', hs₂⟩, hD₂, ⟨τ₂, hτ₂, hq₂⟩⟩
  rw [Set.mem_singleton_iff] at hD₁ hD₂
  rw [hD₁] at hpos hker
  have hker_ae : ∀ᵐ x ∂DX, ∀ᵐ y ∂volume, θ.kernel (x, y) = θ'.kernel (x, y) :=
    Measure.ae_ae_of_ae_prod hker
  -- Pick x with θ.f x ≠ θ'.f x and ∀ᵐ y, θ.kernel (x, y) = θ'.kernel (x, y)
  have hx_ex : ∃ x : Rd d, θ.f x ≠ θ'.f x ∧ ∀ᵐ y ∂volume, θ.kernel (x, y) = θ'.kernel (x, y) := by
    by_contra hnone
    have hsub : {x | θ.f x ≠ θ'.f x} ⊆ {x | ¬ ∀ᵐ y ∂volume, θ.kernel (x, y) = θ'.kernel (x, y)} :=
      fun x hx hy => hnone ⟨x, hx, hy⟩
    have h0 : DX {x | ¬ ∀ᵐ y ∂volume, θ.kernel (x, y) = θ'.kernel (x, y)} = 0 :=
      ae_iff.mp hker_ae
    have hle : DX {x | θ.f x ≠ θ'.f x} ≤ 0 := h0 ▸ measure_mono hsub
    exact absurd (lt_of_lt_of_le hpos hle) (lt_irrefl 0)
  rcases hx_ex with ⟨x, hfx_ne, hy_ae⟩
  let μ₁ := θ.f x
  let μ₂ := θ'.f x
  have hμ : μ₁ ≠ μ₂ := hfx_ne
  let r₁ := Real.sqrt (1 - ρ₁ ^ 2)
  let r₂ := Real.sqrt (1 - ρ₂ ^ 2)
  let a₁ := (inner ℝ v₁ x / σ₁' - ρ₁ * inner ℝ w₁ x / σ₁) / r₁
  let b₁ := (ρ₁ / σ₁) / r₁
  let a₂ := (inner ℝ v₂ x / σ₂' - ρ₂ * inner ℝ w₂ x / σ₂) / r₂
  let b₂ := (ρ₂ / σ₂) / r₂
  have hy_eq_ae : ∀ᵐ y ∂volume,
      Phi (a₁ + b₁ * y) * gaussDensity τ₁ (y - μ₁) =
        Phi (a₂ + b₂ * y) * gaussDensity τ₂ (y - μ₂) := by
    filter_upwards [hy_ae] with y hy
    change obsKernel θ.f θ.s θ.q x y = obsKernel θ'.f θ'.s θ'.q x y at hy
    dsimp only [obsKernel] at hy
    rw [hs₁, hs₂, hq₁, hq₂] at hy
    dsimp only [heckmanSelector] at hy
    have harg1 : (inner ℝ v₁ x / σ₁' + ρ₁ * (y - inner ℝ w₁ x) / σ₁) / Real.sqrt (1 - ρ₁ ^ 2) =
        a₁ + b₁ * y := by
      dsimp [a₁, b₁, r₁]; ring
    have harg2 : (inner ℝ v₂ x / σ₂' + ρ₂ * (y - inner ℝ w₂ x) / σ₂) / Real.sqrt (1 - ρ₂ ^ 2) =
        a₂ + b₂ * y := by
      dsimp [a₂, b₂, r₂]; ring
    rw [harg1, harg2] at hy
    exact hy
  have h_pos_seq : ∀ n : ℕ, ∃ y ≥ (n : ℝ),
      Phi (a₁ + b₁ * y) * gaussDensity τ₁ (y - μ₁) =
        Phi (a₂ + b₂ * y) * gaussDensity τ₂ (y - μ₂) := by
    intro n
    have hnot : ¬ (Set.Ici (n : ℝ) ⊆
        {y | ¬ (Phi (a₁ + b₁ * y) * gaussDensity τ₁ (y - μ₁) =
          Phi (a₂ + b₂ * y) * gaussDensity τ₂ (y - μ₂))}) := by
      intro hsub
      have h0 : volume {y | ¬ (Phi (a₁ + b₁ * y) * gaussDensity τ₁ (y - μ₁) =
          Phi (a₂ + b₂ * y) * gaussDensity τ₂ (y - μ₂))} = 0 := ae_iff.mp hy_eq_ae
      have hinf : volume (Set.Ici (n : ℝ)) = ⊤ := Real.volume_Ici
      have hle := measure_mono (μ := (volume : Measure ℝ)) hsub
      rw [h0, hinf] at hle
      exact absurd hle (by simp)
    rw [Set.not_subset] at hnot
    rcases hnot with ⟨y, hy_mem, hy_eq⟩
    exact ⟨y, hy_mem, not_not.mp hy_eq⟩
  have h_neg_seq : ∀ n : ℕ, ∃ y ≤ -(n : ℝ),
      Phi (a₁ + b₁ * y) * gaussDensity τ₁ (y - μ₁) =
        Phi (a₂ + b₂ * y) * gaussDensity τ₂ (y - μ₂) := by
    intro n
    have hnot : ¬ (Set.Iic (-(n : ℝ)) ⊆
        {y | ¬ (Phi (a₁ + b₁ * y) * gaussDensity τ₁ (y - μ₁) =
          Phi (a₂ + b₂ * y) * gaussDensity τ₂ (y - μ₂))}) := by
      intro hsub
      have h0 : volume {y | ¬ (Phi (a₁ + b₁ * y) * gaussDensity τ₁ (y - μ₁) =
          Phi (a₂ + b₂ * y) * gaussDensity τ₂ (y - μ₂))} = 0 := ae_iff.mp hy_eq_ae
      have hinf : volume (Set.Iic (-(n : ℝ))) = ⊤ := Real.volume_Iic
      have hle := measure_mono (μ := (volume : Measure ℝ)) hsub
      rw [h0, hinf] at hle
      exact absurd hle (by simp)
    rw [Set.not_subset] at hnot
    rcases hnot with ⟨y, hy_mem, hy_eq⟩
    exact ⟨y, hy_mem, not_not.mp hy_eq⟩
  -- Symmetry helpers for negating y and swapping 1 ↔ 2
  have h_pos_neg : ∀ n : ℕ, ∃ y ≥ (n : ℝ),
      Phi (a₁ + (-b₁) * y) * gaussDensity τ₁ (y - (-μ₁)) =
        Phi (a₂ + (-b₂) * y) * gaussDensity τ₂ (y - (-μ₂)) := by
    intro n
    rcases h_neg_seq n with ⟨z, hz_le, hz_eq⟩
    refine ⟨-z, by linarith, ?_⟩
    have harg1 : a₁ + (-b₁) * (-z) = a₁ + b₁ * z := by ring
    have harg2 : a₂ + (-b₂) * (-z) = a₂ + b₂ * z := by ring
    have hgd1 : gaussDensity τ₁ (-z - (-μ₁)) = gaussDensity τ₁ (z - μ₁) := by
      simp only [gaussDensity, gaussianPDFReal_def, sub_zero]
      rw [show (-z - -μ₁) ^ 2 = (z - μ₁) ^ 2 by ring]
    have hgd2 : gaussDensity τ₂ (-z - (-μ₂)) = gaussDensity τ₂ (z - μ₂) := by
      simp only [gaussDensity, gaussianPDFReal_def, sub_zero]
      rw [show (-z - -μ₂) ^ 2 = (z - μ₂) ^ 2 by ring]
    rw [harg1, harg2, hgd1, hgd2]
    exact hz_eq
  rcases le_or_gt 0 b₁ with hb₁ | hb₁ <;> rcases le_or_gt 0 b₂ with hb₂ | hb₂
  · exact quad_asymp_contradiction hτ₁ hτ₂ hb₁ hb₂ hμ h_pos_seq
  · rcases eq_or_lt_of_le hb₁ with hb₁0 | hb₁_pos
    · -- b₁ = 0 ≤ -b₁ and b₂ < 0 ≤ -b₂, so use negated sequence
      exact quad_asymp_contradiction hτ₁ hτ₂ (by linarith) (by linarith) (fun h => hμ (neg_inj.mp h)) h_pos_neg
    · exact opp_sign_contradiction hτ₁ hτ₂ hb₁_pos hb₂ h_pos_seq h_neg_seq
  · rcases eq_or_lt_of_le hb₂ with hb₂0 | hb₂_pos
    · -- b₁ < 0 and b₂ = 0: negated sequence has -b₁ ≥ 0, -b₂ ≥ 0
      exact quad_asymp_contradiction hτ₁ hτ₂ (by linarith) (by linarith) (fun h => hμ (neg_inj.mp h)) h_pos_neg
    · exact opp_sign_contradiction hτ₂ hτ₁ hb₂_pos hb₁
        (fun n => by rcases h_pos_seq n with ⟨y, hy, heq⟩; exact ⟨y, hy, heq.symm⟩)
        (fun n => by rcases h_neg_seq n with ⟨y, hy, heq⟩; exact ⟨y, hy, heq.symm⟩)
  · exact quad_asymp_contradiction hτ₁ hτ₂ (by linarith) (by linarith) (fun h => hμ (neg_inj.mp h)) h_pos_neg
