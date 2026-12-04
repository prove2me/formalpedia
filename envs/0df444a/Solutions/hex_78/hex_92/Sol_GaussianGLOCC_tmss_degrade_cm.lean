-- Prove2me | solution 1 for GaussianGLOCC.tmss_degrade_cm
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:10:04.25554+00:00
-- url     : https://prove2.me/submissions/c6ec24ed-44ab-435a-a5a6-8826db407a12

import Mathlib
import Definitions.hex_0e.hex_0f.Def_GaussianGLOCC_Unilateral
open QAlgorithms.Papers.Independent.Claimed50.P19 (Cov FockIndex DensityKernel GaussianWithCovariance)
open QAlgorithms.Papers.Independent.Claimed50.P37 (reflection)

namespace GaussianGLOCCTmssAux
open GaussianGLOCC

theorem blockA_blockCov {nA nB : ℕ} (A : Cov nA) C (B : Cov nB) :
    blockA (blockCov A C B) = A := by
  ext i j; simp [blockA, blockCov]

theorem blockC_blockCov {nA nB : ℕ} (A : Cov nA) C (B : Cov nB) :
    blockC (blockCov A C B) = C := by
  ext i j; simp [blockC, blockCov]

theorem blockB_blockCov {nA nB : ℕ} (A : Cov nA) C (B : Cov nB) :
    blockB (blockCov A C B) = B := by
  ext i j; simp [blockB, blockCov]

theorem cvec_one (s : ℝ) : cvec ![s] = Matrix.diagonal (fun _ => Real.cosh s) := by
  ext i j; simp [cvec, Matrix.diagonal]

theorem svec_one (s : ℝ) :
    svec ![s] = Matrix.diagonal (fun i => Real.sinh s * reflection 1 i i) := by
  ext i j; simp [svec, Matrix.diagonal]

theorem refl_diag (i : QAlgorithms.Papers.Independent.Frontier30.P08.QuadratureIndex 1) :
    reflection 1 i i * reflection 1 i i = 1 := by
  simp only [reflection, Matrix.diagonal_apply_eq]; split_ifs <;> norm_num

theorem reflection_eq :
    reflection 1 = Matrix.diagonal (fun i => reflection 1 i i) := by
  ext i j; simp [reflection, Matrix.diagonal]

theorem inv_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) (h : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i => (d i)⁻¹) := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]; congr 1; funext i; exact inv_mul_cancel₀ (h i)

end GaussianGLOCCTmssAux

open GaussianGLOCC GaussianGLOCCTmssAux in
theorem solution (r r' : ℝ) (hr' : 0 ≤ r') (hlt : r' < r) :
    1 ≤ (Real.cosh r * Real.cosh r' - 1) / (Real.cosh r - Real.cosh r') ∧
    (∃! r'' : ℝ, 0 ≤ r'' ∧
      Real.cosh r'' = (Real.cosh r * Real.cosh r' - 1) / (Real.cosh r - Real.cosh r')) ∧
    ∀ r'' : ℝ, 0 ≤ r'' →
      Real.cosh r'' = (Real.cosh r * Real.cosh r' - 1) / (Real.cosh r - Real.cosh r') →
      unilateralCM (normalForm ![r'']) (normalForm ![r]) = normalForm ![r'] := by
  have hr : 0 < r := lt_of_le_of_lt hr' hlt
  have hcc : Real.cosh r' < Real.cosh r := by
    rw [Real.cosh_lt_cosh, abs_of_nonneg hr', abs_of_pos hr]; exact hlt
  have hc1' : 1 ≤ Real.cosh r' := Real.one_le_cosh r'
  have hd : 0 < Real.cosh r - Real.cosh r' := by linarith
  set c := Real.cosh r with hc
  set c' := Real.cosh r' with hc'
  have hq : 1 ≤ (c * c' - 1) / (c - c') := by
    rw [le_div_iff₀ hd]; nlinarith
  refine ⟨hq, ⟨Real.arcosh ((c * c' - 1) / (c - c')),
    ⟨Real.arcosh_nonneg hq, Real.cosh_arcosh hq⟩, ?_⟩, ?_⟩
  · rintro y ⟨hy, hyc⟩
    rw [← hyc, Real.arcosh_cosh hy]
  · intro r'' h0 hq''
    have hs : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
    have hs' : 0 ≤ Real.sinh r' := Real.sinh_nonneg_iff.mpr hr'
    have hs'' : 0 ≤ Real.sinh r'' := Real.sinh_nonneg_iff.mpr h0
    have ec : c ^ 2 = 1 + Real.sinh r ^ 2 := by rw [hc]; nlinarith [Real.cosh_sq r]
    have ec' : c' ^ 2 = 1 + Real.sinh r' ^ 2 := by rw [hc']; nlinarith [Real.cosh_sq r']
    have ec'' : Real.cosh r'' ^ 2 = 1 + Real.sinh r'' ^ 2 := by nlinarith [Real.cosh_sq r'']
    have hc''pos : 0 < Real.cosh r'' := Real.cosh_pos r''
    have hc''d : Real.cosh r'' * (c - c') = c * c' - 1 := by
      rw [hq'']; field_simp
    have hsum : 0 < Real.cosh r'' + c := by linarith
    have hsq : (Real.sinh r'' * (c - c')) ^ 2 = (Real.sinh r * Real.sinh r') ^ 2 := by
      have : (Real.sinh r'' * (c - c')) ^ 2 = (Real.cosh r'' * (c - c')) ^ 2 - (c - c') ^ 2 := by
        nlinarith [ec'']
      rw [this, hc''d]; nlinarith [ec, ec']
    have hs''d : Real.sinh r'' * (c - c') = Real.sinh r * Real.sinh r' := by
      have := (sq_eq_sq₀ (mul_nonneg hs'' hd.le) (mul_nonneg hs.le hs')).mp hsq; exact this
    have keyA : Real.cosh r'' - Real.sinh r'' * Real.sinh r'' / (Real.cosh r'' + c) = c' := by
      field_simp
      linear_combination ec'' + hc''d
    have keyB : c - Real.sinh r * Real.sinh r / (Real.cosh r'' + c) = c' := by
      field_simp
      linear_combination ec + hc''d
    have keyC : Real.sinh r'' * Real.sinh r / (Real.cosh r'' + c) = Real.sinh r' := by
      rw [div_eq_iff hsum.ne']
      apply mul_right_cancel₀ hd.ne'
      linear_combination Real.sinh r * hs''d - Real.sinh r' * hc''d - Real.sinh r' * ec
    unfold unilateralCM normalForm
    simp only [blockA_blockCov, blockB_blockCov, blockC_blockCov, svec_one, cvec_one]
    rw [reflection_eq]
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_add, Matrix.diagonal_transpose]
    rw [inv_diag _ (fun i => by
      have := refl_diag i
      nlinarith [hsum])]
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_sub]
    congr 1 <;> congr 1 <;> funext i <;> have h := refl_diag i
    all_goals
      simp only [Matrix.diagonal_apply_eq]
      have e1 : reflection 1 i i * Real.cosh r'' * reflection 1 i i = Real.cosh r'' := by
        linear_combination Real.cosh r'' * h
      rw [e1]; try rw [← hc]
      try rw [← hc']
      rw [div_eq_mul_inv] at keyA keyB keyC
    · linear_combination keyA - Real.sinh r'' ^ 2 * (Real.cosh r'' + c)⁻¹ *
        (reflection 1 i i * reflection 1 i i + 1) * h
    · linear_combination reflection 1 i i * keyC + Real.sinh r'' * Real.sinh r *
        (Real.cosh r'' + c)⁻¹ * reflection 1 i i * h
    · linear_combination keyB - Real.sinh r ^ 2 * (Real.cosh r'' + c)⁻¹ * h
