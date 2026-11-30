-- Prove2me | solution 1 for SKHessianAscent.lemma_B_2
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T04:30:56.008879+00:00
-- url     : https://prove2.me/submissions/473f63f6-dad6-469c-bb8b-111cb152612a

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (hY : Measurable Y) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    let μ : ℕ → ℝ := fun r => ∫ ω, Real.tanh (Y ω) ^ r ∂P
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      !![((1 - 4 * μ 2 + 3 * μ 4 : ℝ) : ℂ), ((2 * (μ 1 - μ 3) : ℝ) : ℂ);
         ((μ 3 - μ 1 : ℝ) : ℂ), ((1 - μ 2 : ℝ) : ℂ)]
    spectralRadius ℂ (((β ^ 2 : ℝ) : ℂ) • M) < 1 := by
  dsimp only
  let t : Ω → ℝ := fun ω => Real.tanh (Y ω)
  let μ : ℕ → ℝ := fun r => ∫ ω, t ω ^ r ∂P
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    !![((1 - 4 * μ 2 + 3 * μ 4 : ℝ) : ℂ), ((2 * (μ 1 - μ 3) : ℝ) : ℂ);
       ((μ 3 - μ 1 : ℝ) : ℂ), ((1 - μ 2 : ℝ) : ℂ)]
  have ht_abs : ∀ x : ℝ, |Real.tanh x| ≤ 1 := by
    intro x
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hexp_pos : 0 < Real.exp x + Real.exp (-x) := add_pos (Real.exp_pos x) (Real.exp_pos (-x))
    rw [div_div_div_cancel_right₀ two_ne_zero, abs_div, abs_of_pos hexp_pos, div_le_one hexp_pos]
    rw [abs_sub_le_iff]
    constructor <;> linarith [Real.exp_pos x, Real.exp_pos (-x)]
  have ht_bdd : ∀ ω : Ω, |t ω| ≤ 1 := fun ω => ht_abs (Y ω)
  have ht_sq : ∀ ω : Ω, t ω ^ 2 ≤ 1 := fun ω => by
    have := ht_bdd ω
    nlinarith [abs_le.mp this]
  have ht_meas : Measurable t := by
    have hfun : t = fun ω => (Real.exp (Y ω) - Real.exp (-(Y ω))) /
        (Real.exp (Y ω) + Real.exp (-(Y ω))) := by
      ext ω
      dsimp [t]
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, div_div_div_cancel_right₀ two_ne_zero]
    rw [hfun]
    exact ((Real.measurable_exp.comp hY).sub (Real.measurable_exp.comp hY.neg)).div
      ((Real.measurable_exp.comp hY).add (Real.measurable_exp.comp hY.neg))
  have hint_pow : ∀ r : ℕ, Integrable (fun ω => t ω ^ r) P := by
    intro r
    refine Integrable.of_bound (ht_meas.pow_const r).aestronglyMeasurable 1 ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (ht_bdd ω)
  let a : ℝ := 1 - 4 * μ 2 + 3 * μ 4
  let b : ℝ := μ 1 - μ 3
  let d : ℝ := 1 - μ 2
  let q : ℝ := μ 2 - μ 4
  let detM : ℝ := a * d + 2 * b ^ 2
  have ha_eq : a = d - 3 * q := by dsimp [a, d, q]; ring
  have hd_int : d = ∫ ω, (1 - t ω ^ 2) ∂P := by
    dsimp [d, μ]
    rw [integral_sub (integrable_const _) (hint_pow 2), integral_const]
    simp
  have hq_int : q = ∫ ω, (t ω ^ 2 * (1 - t ω ^ 2)) ∂P := by
    dsimp [q, μ]
    have hfun : (fun ω => t ω ^ 2 * (1 - t ω ^ 2)) = fun ω => t ω ^ 2 - t ω ^ 4 := by
      ext ω; ring
    rw [hfun, integral_sub (hint_pow 2) (hint_pow 4)]
  have hb_int : b = ∫ ω, (t ω * (1 - t ω ^ 2)) ∂P := by
    dsimp [b, μ]
    have hfun : (fun ω => t ω * (1 - t ω ^ 2)) = fun ω => t ω ^ 1 - t ω ^ 3 := by
      ext ω; ring
    rw [hfun, integral_sub (hint_pow 1) (hint_pow 3)]
  have ha_int : a = ∫ ω, (1 - 4 * t ω ^ 2 + 3 * t ω ^ 4) ∂P := by
    dsimp [a, μ]
    rw [integral_add (f := fun ω => 1 - 4 * t ω ^ 2) (g := fun ω => 3 * t ω ^ 4)
      ((integrable_const _).sub ((hint_pow 2).const_mul 4)) ((hint_pow 4).const_mul 3)]
    rw [integral_sub (f := fun _ => (1 : ℝ)) (g := fun ω => 4 * t ω ^ 2)
      (integrable_const _) ((hint_pow 2).const_mul 4), integral_const,
      integral_const_mul, integral_const_mul]
    simp
  have h_one_sub_t2_int : Integrable (fun ω => 1 - t ω ^ 2) P :=
    (integrable_const _).sub (hint_pow 2)
  have h_t_one_sub_t2_int : Integrable (fun ω => t ω * (1 - t ω ^ 2)) P := by
    have hfun : (fun ω => t ω * (1 - t ω ^ 2)) = fun ω => t ω ^ 1 - t ω ^ 3 := by
      ext ω; ring
    rw [hfun]
    exact (hint_pow 1).sub (hint_pow 3)
  have h_t2_one_sub_t2_int : Integrable (fun ω => t ω ^ 2 * (1 - t ω ^ 2)) P := by
    have hfun : (fun ω => t ω ^ 2 * (1 - t ω ^ 2)) = fun ω => t ω ^ 2 - t ω ^ 4 := by
      ext ω; ring
    rw [hfun]
    exact (hint_pow 2).sub (hint_pow 4)
  have hd_nonneg : 0 ≤ d := by
    rw [hd_int]
    exact integral_nonneg fun ω => sub_nonneg.mpr (ht_sq ω)
  have hd_le_one : d ≤ 1 := by
    rw [hd_int]
    calc ∫ ω, (1 - t ω ^ 2) ∂P ≤ ∫ ω, (1 : ℝ) ∂P :=
          integral_mono h_one_sub_t2_int (integrable_const _) fun ω => by nlinarith [sq_nonneg (t ω)]
      _ = 1 := by simp
  have hq_nonneg : 0 ≤ q := by
    rw [hq_int]
    exact integral_nonneg fun ω => mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (ht_sq ω))
  have ha_bounds : -1 / 3 ≤ a ∧ a ≤ 1 := by
    rw [ha_int]
    have h_int_a : Integrable (fun ω => 1 - 4 * t ω ^ 2 + 3 * t ω ^ 4) P :=
      ((integrable_const _).sub ((hint_pow 2).const_mul 4)).add ((hint_pow 4).const_mul 3)
    constructor
    · calc (-1 / 3 : ℝ) = ∫ _, (-1 / 3 : ℝ) ∂P := by simp
        _ ≤ ∫ ω, (1 - 4 * t ω ^ 2 + 3 * t ω ^ 4) ∂P :=
            integral_mono (integrable_const _) h_int_a fun ω => by
              nlinarith [sq_nonneg (t ω ^ 2 - 2 / 3)]
    · calc ∫ ω, (1 - 4 * t ω ^ 2 + 3 * t ω ^ 4) ∂P ≤ ∫ _, (1 : ℝ) ∂P :=
            integral_mono h_int_a (integrable_const _) fun ω => by
              have h4 : 0 ≤ 4 - 3 * t ω ^ 2 := by nlinarith [ht_sq ω]
              nlinarith [sq_nonneg (t ω)]
        _ = 1 := by simp
  have hcs : b ^ 2 ≤ d * q := by
    have hquad : ∀ x : ℝ, 0 ≤ d * x ^ 2 - 2 * b * x + q := by
      intro x
      have hint_quad : Integrable (fun ω => (1 - t ω ^ 2) * (x - t ω) ^ 2) P := by
        have hfun : (fun ω => (1 - t ω ^ 2) * (x - t ω) ^ 2) =
            fun ω => x ^ 2 * (1 - t ω ^ 2) - 2 * x * (t ω * (1 - t ω ^ 2)) + t ω ^ 2 * (1 - t ω ^ 2) := by
          ext ω; ring
        rw [hfun]
        exact ((h_one_sub_t2_int.const_mul _).sub (h_t_one_sub_t2_int.const_mul _)).add h_t2_one_sub_t2_int
      have h0 : 0 ≤ ∫ ω, (1 - t ω ^ 2) * (x - t ω) ^ 2 ∂P :=
        integral_nonneg fun ω => mul_nonneg (sub_nonneg.mpr (ht_sq ω)) (sq_nonneg _)
      have heval : ∫ ω, (1 - t ω ^ 2) * (x - t ω) ^ 2 ∂P = d * x ^ 2 - 2 * b * x + q := by
        have hfun : (fun ω => (1 - t ω ^ 2) * (x - t ω) ^ 2) =
            fun ω => x ^ 2 * (1 - t ω ^ 2) - 2 * x * (t ω * (1 - t ω ^ 2)) + t ω ^ 2 * (1 - t ω ^ 2) := by
          ext ω; ring
        rw [hfun,
          integral_add (f := fun ω => x ^ 2 * (1 - t ω ^ 2) - 2 * x * (t ω * (1 - t ω ^ 2)))
            (g := fun ω => t ω ^ 2 * (1 - t ω ^ 2))
            ((h_one_sub_t2_int.const_mul _).sub (h_t_one_sub_t2_int.const_mul _)) h_t2_one_sub_t2_int,
          integral_sub (f := fun ω => x ^ 2 * (1 - t ω ^ 2)) (g := fun ω => 2 * x * (t ω * (1 - t ω ^ 2)))
            (h_one_sub_t2_int.const_mul _) (h_t_one_sub_t2_int.const_mul _),
          integral_const_mul, integral_const_mul, ← hd_int, ← hb_int, ← hq_int]
        ring
      linarith
    rcases eq_or_lt_of_le hd_nonneg with hd0 | hdpos
    · have hb0 : b = 0 := by
        by_contra hbnz
        have hcontra := hquad ((q + 1) / (2 * b))
        rw [← hd0] at hcontra
        have hsimp : 0 * ((q + 1) / (2 * b)) ^ 2 - 2 * b * ((q + 1) / (2 * b)) + q = -1 := by
          field_simp [hbnz]
          ring
        linarith
      rw [hb0, ← hd0]
      norm_num
    · have hval := hquad (b / d)
      have hmul : 0 ≤ d * (d * (b / d) ^ 2 - 2 * b * (b / d) + q) := mul_nonneg hdpos.le hval
      have hsimp : d * (d * (b / d) ^ 2 - 2 * b * (b / d) + q) = d * q - b ^ 2 := by
        field_simp [hdpos.ne']
        ring
      linarith
  have hdet_le_one : detM ≤ 1 := by
    have hdet_le : detM ≤ d * (d - q) := by
      dsimp [detM]
      nlinarith
    have h_dq_nonneg : 0 ≤ d - q := by
      rw [hd_int, hq_int, ← integral_sub h_one_sub_t2_int h_t2_one_sub_t2_int]
      exact integral_nonneg fun ω => by
        have : (1 - t ω ^ 2) - t ω ^ 2 * (1 - t ω ^ 2) = (1 - t ω ^ 2) ^ 2 := by ring
        rw [this]
        exact sq_nonneg _
    nlinarith
  have hpoly_pos : (0 : ℝ) ≤ (1 - a) * (1 - d) + 2 * b ^ 2 := by
    have : (1 - a) * (1 - d) + 2 * b ^ 2 = (1 - a) * (1 - d) + 2 * b ^ 2 := rfl
    nlinarith [ha_bounds.2, hd_le_one, sq_nonneg b]
  have hpoly_neg : (0 : ℝ) ≤ (1 + a) * (1 + d) + 2 * b ^ 2 := by
    nlinarith [ha_bounds.1, hd_nonneg, sq_nonneg b]
  have hspec : spectralRadius ℂ (((β ^ 2 : ℝ) : ℂ) • M) ≤ ENNReal.ofReal (β ^ 2) := by
    refine iSup₂_le fun lam hlam => ?_
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      Matrix.det_fin_two] at hlam
    simp only [Matrix.sub_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_one, mul_zero,
      M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hlam
    have hchar : (lam - ((β ^ 2 * a : ℝ) : ℂ)) * (lam - ((β ^ 2 * d : ℝ) : ℂ)) +
        2 * (((β ^ 2 * b : ℝ) : ℂ)) ^ 2 = 0 := by
      have hnorm : ((1 - 4 * μ 2 + 3 * μ 4 : ℝ) : ℂ) = (a : ℂ) ∧
          ((2 * (μ 1 - μ 3) : ℝ) : ℂ) = ((2 * b : ℝ) : ℂ) ∧
          ((μ 3 - μ 1 : ℝ) : ℂ) = ((-b : ℝ) : ℂ) ∧
          ((1 - μ 2 : ℝ) : ℂ) = (d : ℂ) := by
        refine ⟨rfl, rfl, ?_, rfl⟩
        push_cast [b]
        ring
      rw [hnorm.1, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2] at hlam
      push_cast at hlam ⊢
      linear_combination hlam
    have hnorm_lam : ‖lam‖ ≤ β ^ 2 := by
      rcases eq_or_lt_of_le hβ0 with rfl | hβpos
      · have hlam2 : lam ^ 2 = 0 := by
          simpa using hchar
        have hlam0 : lam = 0 := sq_eq_zero_iff.mp hlam2
        simp [hlam0]
      · have hβ2pos : 0 < β ^ 2 := sq_pos_of_pos hβpos
        have hβ2c_ne : ((β ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ2pos.ne'
        let z : ℂ := lam / ((β ^ 2 : ℝ) : ℂ)
        have hlam_eq : lam = ((β ^ 2 : ℝ) : ℂ) * z := by
          dsimp [z]
          exact (mul_div_cancel₀ lam hβ2c_ne).symm
        have hz_eq : z ^ 2 - ((a + d : ℝ) : ℂ) * z + (detM : ℂ) = 0 := by
          have h1 : ((β ^ 2 : ℝ) : ℂ) ^ 2 * (z ^ 2 - ((a + d : ℝ) : ℂ) * z + (detM : ℂ)) = 0 := by
            calc ((β ^ 2 : ℝ) : ℂ) ^ 2 * (z ^ 2 - ((a + d : ℝ) : ℂ) * z + (detM : ℂ))
                = (((β ^ 2 : ℝ) : ℂ) * z - ((β ^ 2 * a : ℝ) : ℂ)) *
                    (((β ^ 2 : ℝ) : ℂ) * z - ((β ^ 2 * d : ℝ) : ℂ)) +
                    2 * (((β ^ 2 * b : ℝ) : ℂ)) ^ 2 := by
                  dsimp [detM]
                  push_cast
                  ring
              _ = 0 := by rwa [← hlam_eq]
          exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hβ2c_ne)
        have him : 2 * z.re * z.im - (a + d) * z.im = 0 := by
          have h := congr_arg Complex.im hz_eq
          simp only [Complex.zero_im, Complex.add_im, Complex.sub_im, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, sq, zero_mul, add_zero] at h
          linarith
        have hre : z.re ^ 2 - z.im ^ 2 - (a + d) * z.re + detM = 0 := by
          have h := congr_arg Complex.re hz_eq
          simp only [Complex.zero_re, Complex.add_re, Complex.sub_re, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, sq, zero_mul, sub_zero] at h
          linarith
        have hz_normsq : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
          have hsum_le : a + d ≤ 2 := by linarith [ha_bounds.2, hd_le_one]
          have hsum_ge : -2 ≤ a + d := by linarith [ha_bounds.1, hd_nonneg]
          by_cases him0 : z.im = 0
          · have hre0 : z.re ^ 2 - (a + d) * z.re + detM = 0 := by
              rw [him0] at hre
              linarith
            have hpoly1 : (1 - z.re) * (1 + z.re - (a + d)) = (1 - a) * (1 - d) + 2 * b ^ 2 := by
              have hd_eq : detM = a * d + 2 * b ^ 2 := rfl
              linarith [hre0, hd_eq]
            have hpoly2 : (1 + z.re) * (1 - z.re + (a + d)) = (1 + a) * (1 + d) + 2 * b ^ 2 := by
              have hd_eq : detM = a * d + 2 * b ^ 2 := rfl
              linarith [hre0, hd_eq]
            have hle1 : z.re ≤ 1 := by
              by_contra hgt
              push Not at hgt
              have hneg1 : 1 - z.re < 0 := by linarith
              have hpos2 : 0 < 1 + z.re - (a + d) := by linarith
              have hprod : (1 - z.re) * (1 + z.re - (a + d)) < 0 :=
                mul_neg_of_neg_of_pos hneg1 hpos2
              linarith
            have hge1 : -1 ≤ z.re := by
              by_contra hlt
              push Not at hlt
              have hneg1 : 1 + z.re < 0 := by linarith
              have hpos2 : 0 < 1 - z.re + (a + d) := by linarith
              have hprod : (1 + z.re) * (1 - z.re + (a + d)) < 0 :=
                mul_neg_of_neg_of_pos hneg1 hpos2
              linarith
            have hz2 : z.re ^ 2 ≤ 1 := by
              have hprod : 0 ≤ (1 - z.re) * (1 + z.re) :=
                mul_nonneg (sub_nonneg.mpr hle1) (by linarith)
              linarith
            rw [him0]
            linarith
          · have h2re : 2 * z.re = a + d := by
              have hfac : (2 * z.re - (a + d)) * z.im = 0 := by linarith
              exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right him0)
            have hre_sq : z.re ^ 2 - z.im ^ 2 - (2 * z.re) * z.re + detM = 0 := by
              rwa [← h2re] at hre
            have hsum_sq : z.re ^ 2 + z.im ^ 2 = detM := by linarith
            linarith [hdet_le_one]
        have hz_norm : ‖z‖ ≤ 1 := by
          rw [Complex.norm_def, Real.sqrt_le_one]
          simpa [Complex.normSq_apply, sq] using hz_normsq
        rw [hlam_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg β)]
        exact (mul_le_of_le_one_right (sq_nonneg β) hz_norm)
    have hcoe : (‖lam‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖lam‖ := ENNReal.ofReal_coe_nnreal.symm
    rw [hcoe]
    convert ENNReal.ofReal_le_ofReal hnorm_lam
  have hlt : ENNReal.ofReal (β ^ 2) < 1 := by
    rw [ENNReal.ofReal_lt_one]
    nlinarith
  exact lt_of_le_of_lt hspec hlt
