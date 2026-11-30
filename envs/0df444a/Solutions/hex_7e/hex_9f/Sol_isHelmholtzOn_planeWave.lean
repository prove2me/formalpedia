-- Prove2me | solution 1 for isHelmholtzOn_planeWave
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:00:03.861155+00:00
-- url     : https://prove2.me/submissions/1e4a32c7-197f-4c33-b130-4137eef6ea94

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_04.hex_6b.Thm_pwL_apply
public import Theorems.hex_ff.hex_90.Thm_fderiv_fderiv_planeWave
public import Theorems.hex_6d.hex_73.Thm_contDiff_planeWave

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {k : ℝ} {ξ : ℂ} (hξ : ‖ξ‖ = k / (2 * π)) (Ω : Set ℂ) :
    IsHelmholtzOn k (planeWave ξ) Ω := by
  refine ⟨(contDiff_planeWave ξ).contDiffOn, fun z _ => ?_⟩
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [fderiv_fderiv_planeWave, fderiv_fderiv_planeWave, pwL_apply, pwL_apply]
  have h1 : ⟪ξ, (1 : ℂ)⟫_ℝ = ξ.re := by simp [Complex.inner]
  have h2 : ⟪ξ, I⟫_ℝ = ξ.im := by simp [Complex.inner]
  rw [h1, h2]
  have hk : (k : ℂ) = 2 * π * ‖ξ‖ := by
    rw [hξ]; push_cast; field_simp
  have hn : (‖ξ‖ : ℂ) ^ 2 = (ξ.re : ℂ) ^ 2 + (ξ.im : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_apply]; push_cast; ring
  rw [hk]
  linear_combination (4 * (π : ℂ) ^ 2 * planeWave ξ z) * hn +
    (4 * (π : ℂ) ^ 2 * planeWave ξ z * ((ξ.re : ℂ) ^ 2 + (ξ.im : ℂ) ^ 2)) * Complex.I_sq
