-- Prove2me | solution 1 for MindUploadingTheory.mut33_characteristic_stability_boundary
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T11:52:05.84672+00:00
-- url     : https://prove2.me/submissions/38c647ca-452c-4462-a6b3-bbd9da80bad6

import Mathlib
import Definitions.hex_91.hex_e1.Def_MUT_DelaySynchronization
open scoped BigOperators
open Set Filter

theorem solution (b τ : ℝ) (hb : 0 < b) (hτ : 0 < τ) :
    (∀ z : ℂ, MindUploadingTheory.MUT_DelayCharacteristic b τ z = 0 → z.re < 0) ↔
      b*τ < Real.pi/2 := by
  constructor
  · intro H
    by_contra hcon
    push_neg at hcon
    set a := b * τ with ha
    have hapos : 0 < a := mul_pos hb hτ
    have hpi : 0 < Real.pi := Real.pi_pos
    -- g y
    let g : ℝ → ℝ := fun y => y / Real.sin y * Real.exp (-y * Real.cos y / Real.sin y)
    set s : ℝ := Real.pi / 2 / a with hs
    have hs0 : 0 < s := by positivity
    have hs1 : s ≤ 1 := by
      rw [hs, div_le_one hapos]; exact hcon
    set y1 : ℝ := Real.pi - Real.arcsin s with hy1
    have hasin_pos : 0 < Real.arcsin s := Real.arcsin_pos.mpr hs0
    have hasin_le : Real.arcsin s ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two s
    have hy1a : Real.pi / 2 ≤ y1 := by rw [hy1]; linarith
    have hy1b : y1 < Real.pi := by rw [hy1]; linarith
    have hsin1 : Real.sin y1 = s := by
      rw [hy1, Real.sin_pi_sub, Real.sin_arcsin (by linarith) hs1]
    have hsinpos : ∀ y ∈ Icc (Real.pi/2) y1, 0 < Real.sin y := by
      intro y hy
      apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [hy.1, hy.2]
    have hcont : ContinuousOn g (Icc (Real.pi/2) y1) := by
      apply ContinuousOn.mul
      · exact continuousOn_id.div Real.continuous_sin.continuousOn (fun y hy => (hsinpos y hy).ne')
      · apply Real.continuous_exp.comp_continuousOn
        exact (continuousOn_id.neg.mul Real.continuous_cos.continuousOn).div Real.continuous_sin.continuousOn (fun y hy => (hsinpos y hy).ne')
    have hg0 : g (Real.pi/2) = Real.pi/2 := by
      simp [g]
    have hg1 : a ≤ g y1 := by
      simp only [g]
      rw [hsin1]
      have hcos : Real.cos y1 ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hy1a (by linarith)
      have hexp : 1 ≤ Real.exp (-y1 * Real.cos y1 / s) := by
        apply Real.one_le_exp
        have : 0 ≤ -y1 * Real.cos y1 := by nlinarith
        exact div_nonneg this hs0.le
      have : a = Real.pi / 2 / s := by rw [hs]; field_simp
      have h2 : Real.pi / 2 / s ≤ y1 / s := by
        apply div_le_div_of_nonneg_right hy1a hs0.le
      calc a = Real.pi / 2 / s := this
        _ ≤ y1 / s := h2
        _ = y1 / s * 1 := by ring
        _ ≤ y1 / s * Real.exp (-y1 * Real.cos y1 / s) := by
          apply mul_le_mul_of_nonneg_left hexp; exact div_nonneg (by linarith) hs0.le
    have hle : Real.pi/2 ≤ y1 := hy1a
    obtain ⟨y, hy, hgy⟩ := intermediate_value_Icc hle hcont ⟨by rw [hg0]; exact hcon, hg1⟩
    have hsy := hsinpos y hy
    have hypos : 0 < y := by linarith [hy.1]
    have hcosy : Real.cos y ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hy.1 (by linarith [hy.2])
    set x : ℝ := -y * Real.cos y / Real.sin y with hx
    have hx0 : 0 ≤ x := by
      rw [hx]; apply div_nonneg _ hsy.le; nlinarith
    have hgy' : y / Real.sin y * Real.exp x = a := hgy
    have key : b * Real.exp (-x) = y / (τ * Real.sin y) := by
      have : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
      have hτ' := hτ.ne'
      have hs' := hsy.ne'
      have h3 : b = a / τ := by rw [ha]; field_simp
      rw [h3, ← hgy']
      field_simp
      rw [mul_comm]; exact this
    have hτc : (τ:ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
    have hzre : (((x:ℂ) + (y:ℂ) * Complex.I) / (τ:ℂ)).re = x / τ := by
      rw [Complex.div_ofReal_re]; simp
    have hzim : (((x:ℂ) + (y:ℂ) * Complex.I) / (τ:ℂ)).im = y / τ := by
      rw [Complex.div_ofReal_im]; simp
    have hroot := H (((x:ℂ) + (y:ℂ) * Complex.I) / (τ:ℂ)) (by
      unfold MindUploadingTheory.MUT_DelayCharacteristic
      have e1 : (τ:ℂ) * (((x:ℂ) + (y:ℂ) * Complex.I) / (τ:ℂ)) = (x:ℂ) + (y:ℂ) * Complex.I := by
        field_simp
      rw [e1]
      have hwre : (-((x:ℂ) + (y:ℂ) * Complex.I)).re = -x := by simp
      have hwim : (-((x:ℂ) + (y:ℂ) * Complex.I)).im = -y := by simp
      have hτ' := hτ.ne'
      have hs' := hsy.ne'
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_re, hwre, hwim, hzre, hzim, Complex.zero_re, Complex.zero_im, zero_mul, sub_zero, Real.cos_neg]
        have : b * (Real.exp (-x) * Real.cos y) = (b * Real.exp (-x)) * Real.cos y := by ring
        rw [this, key, hx]
        field_simp
        ring
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_im, hwre, hwim, hzre, hzim, Complex.zero_re, Complex.zero_im, zero_mul, add_zero, Real.sin_neg]
        have : b * (Real.exp (-x) * -Real.sin y) = -((b * Real.exp (-x)) * Real.sin y) := by ring
        rw [this, key]
        field_simp
        ring)
    rw [hzre] at hroot
    have : 0 ≤ x / τ := div_nonneg hx0 hτ.le
    linarith
  · intro h z hz
    by_contra hre
    have hre : 0 ≤ z.re := not_lt.mp hre
    unfold MindUploadingTheory.MUT_DelayCharacteristic at hz
    have hwre : (-((τ:ℂ) * z)).re = -(τ * z.re) := by simp
    have hwim : (-((τ:ℂ) * z)).im = -(τ * z.im) := by simp
    have h1 := congrArg Complex.re hz
    have h2 := congrArg Complex.im hz
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_re, Complex.exp_im, hwre, hwim, Complex.zero_re, Complex.zero_im, zero_mul, sub_zero, add_zero, Real.cos_neg, Real.sin_neg] at h1 h2
    have hE : Real.exp (-(τ * z.re)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have := mul_nonneg hτ.le hre
      linarith
    have hEpos := Real.exp_pos (-(τ * z.re))
    have hy : |z.im| ≤ b := by
      have : z.im = b * Real.exp (-(τ * z.re)) * Real.sin (τ * z.im) := by linarith
      rw [this, abs_mul, abs_mul, abs_of_pos hb, abs_of_pos hEpos]
      have hsn : |Real.sin (τ * z.im)| ≤ 1 := Real.abs_sin_le_one _
      calc b * Real.exp (-(τ * z.re)) * |Real.sin (τ * z.im)| ≤ b * 1 * 1 := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hE hb.le) hsn (abs_nonneg _) (by positivity)
        _ = b := by ring
    have hty : |τ * z.im| < Real.pi / 2 := by
      rw [abs_mul, abs_of_pos hτ]
      calc τ * |z.im| ≤ τ * b := mul_le_mul_of_nonneg_left hy hτ.le
        _ = b * τ := by ring
        _ < _ := h
    have hcos : 0 < Real.cos (τ * z.im) := by
      apply Real.cos_pos_of_mem_Ioo
      constructor
      · linarith [neg_abs_le (τ * z.im)]
      · linarith [le_abs_self (τ * z.im)]
    have : 0 < b * Real.exp (-(τ * z.re)) * Real.cos (τ * z.im) := by positivity
    linarith

