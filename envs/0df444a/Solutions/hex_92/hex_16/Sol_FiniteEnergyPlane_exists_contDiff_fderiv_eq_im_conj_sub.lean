-- Prove2me | solution 1 for FiniteEnergyPlane.exists_contDiff_fderiv_eq_im_conj_sub
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T00:10:39.694189+00:00
-- url     : https://prove2.me/submissions/bd28d320-eabf-419d-8f07-1eafefc71b2e

import Mathlib
import Theorems.hex_f5.hex_c1.Thm_NewtonCartan_contDiff_primitive_of_closed_oneForm



/-! Plumbing for real-linear maps of `ℂ`: coordinates, determinant, and the area form. -/
namespace FiniteEnergyPlane

theorem lrc_coord_apply (A : ℂ →L[ℝ] ℂ) (w : ℂ) : A w = w.re • A 1 + w.im • A Complex.I := by
  have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
  conv_lhs => rw [hw]
  rw [map_add, map_smul, map_smul]

theorem lrc_coord_det (A : ℂ →L[ℝ] ℂ) : LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) =
    (A 1).re * (A Complex.I).im - (A Complex.I).re * (A 1).im := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]

theorem lrc_area_map_map (A : ℂ →L[ℝ] ℂ) (x u : ℂ) :
    (starRingEnd ℂ (A x) * A u).im = LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) * (starRingEnd ℂ x * u).im := by
  rw [lrc_coord_det, lrc_coord_apply A x, lrc_coord_apply A u]
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
    Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re]
  ring

theorem lrc_area_smul_left (k : ℝ) (x u : ℂ) :
    (starRingEnd ℂ (k • x) * u).im = k * (starRingEnd ℂ x * u).im := by
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

theorem lrc_area_sub_left (x y u : ℂ) :
    (starRingEnd ℂ (x - y) * u).im = (starRingEnd ℂ x * u).im - (starRingEnd ℂ y * u).im := by
  rw [map_sub, sub_mul, Complex.sub_im]

/-- The area form is nondegenerate. -/
theorem lrc_eq_zero_of_area (z : ℂ) (h1 : (starRingEnd ℂ z * 1).im = 0)
    (hI : (starRingEnd ℂ z * Complex.I).im = 0) : z = 0 := by
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im] at h1 hI
  apply Complex.ext <;> simp <;> linarith

theorem lrc_coord_trace (A : ℂ →L[ℝ] ℂ) : LinearMap.trace ℝ ℂ (A : ℂ →ₗ[ℝ] ℂ) =
    (A 1).re + (A Complex.I).im := by
  rw [LinearMap.trace_eq_matrix_trace ℝ Complex.basisOneI, Matrix.trace_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]

theorem lrc_area_trace (A : ℂ →L[ℝ] ℂ) (x y : ℂ) :
    (starRingEnd ℂ (A x) * y).im - (starRingEnd ℂ (A y) * x).im =
      LinearMap.trace ℝ ℂ (A : ℂ →ₗ[ℝ] ℂ) * (starRingEnd ℂ x * y).im := by
  rw [lrc_coord_trace, lrc_coord_apply A x, lrc_coord_apply A y]
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
    Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re]
  ring

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open scoped ContDiff

theorem exists_contDiff_fderiv_eq_im_conj_sub_aux (ψ X : ℂ → ℂ) (hψ : ContDiff ℝ ∞ ψ)
    (hX : ContDiff ℝ ∞ X)
    (h : ∀ z, LinearMap.det (fderiv ℝ ψ z : ℂ →ₗ[ℝ] ℂ) =
      LinearMap.trace ℝ ℂ (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ)) :
    ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ ∀ z v, fderiv ℝ g z v =
      (starRingEnd ℂ (ψ z) * fderiv ℝ ψ z v).im / 2 - (starRingEnd ℂ (X z) * v).im := by
  let M : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  let C : ℂ →L[ℝ] ℂ := (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  let σf : ℂ → ℂ →L[ℝ] ℝ := fun z =>
    (1 / 2 : ℝ) • (Complex.imCLM ∘L (M (C (ψ z)) ∘L fderiv ℝ ψ z)) -
      Complex.imCLM ∘L M (C (X z))
  have hσapp : ∀ z v, σf z v =
      (starRingEnd ℂ (ψ z) * fderiv ℝ ψ z v).im / 2 - (starRingEnd ℂ (X z) * v).im := by
    intro z v
    simp only [σf, M, C, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', Complex.imCLM_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul]
    ring
  have hDψ : ContDiff ℝ ∞ (fderiv ℝ ψ) := hψ.fderiv_right (m := ∞) le_rfl
  have hDX : ContDiff ℝ ∞ (fderiv ℝ X) := hX.fderiv_right (m := ∞) le_rfl
  have hσf : ContDiff ℝ ∞ σf := by
    have h1 : ContDiff ℝ ∞ (fun z => M (C (ψ z))) := M.contDiff.comp (C.contDiff.comp hψ)
    have h2 : ContDiff ℝ ∞ (fun z => M (C (X z))) := M.contDiff.comp (C.contDiff.comp hX)
    exact ((contDiff_const.clm_comp (h1.clm_comp hDψ)).const_smul _).sub
      (contDiff_const.clm_comp h2)
  -- the directional derivatives of the scalar functions `z ↦ σf z y`
  have hderiv : ∀ a x y, fderiv ℝ σf a x y =
      ((starRingEnd ℂ (fderiv ℝ ψ a x) * fderiv ℝ ψ a y).im +
        (starRingEnd ℂ (ψ a) * fderiv ℝ (fderiv ℝ ψ) a x y).im) / 2 -
        (starRingEnd ℂ (fderiv ℝ X a x) * y).im := by
    intro a x y
    have hσd : DifferentiableAt ℝ σf a := hσf.differentiable (by simp) a
    have hev : fderiv ℝ σf a x y = fderiv ℝ (fun z => σf z y) a x := by
      rw [fderiv_clm_apply hσd (differentiableAt_const y)]; simp
    rw [hev]
    have hfun : (fun z => σf z y) = fun z =>
        (starRingEnd ℂ (ψ z) * fderiv ℝ ψ z y).im / 2 - (starRingEnd ℂ (X z) * y).im := by
      funext z; exact hσapp z y
    rw [hfun]
    have hψa : HasFDerivAt ψ (fderiv ℝ ψ a) a := (hψ.differentiable (by simp) a).hasFDerivAt
    have hXa : HasFDerivAt X (fderiv ℝ X a) a := (hX.differentiable (by simp) a).hasFDerivAt
    have hD2 : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) a) a :=
      (hDψ.differentiable (by simp) a).hasFDerivAt
    have hCψ : HasFDerivAt (fun z => starRingEnd ℂ (ψ z)) (C ∘L fderiv ℝ ψ a) a :=
      C.hasFDerivAt.comp a hψa
    have hCX : HasFDerivAt (fun z => starRingEnd ℂ (X z)) (C ∘L fderiv ℝ X a) a :=
      C.hasFDerivAt.comp a hXa
    have hG : HasFDerivAt (fun z => fderiv ℝ ψ z y)
        ((fderiv ℝ ψ a).comp (0 : ℂ →L[ℝ] ℂ) + (fderiv ℝ (fderiv ℝ ψ) a).flip y) a :=
      hD2.clm_apply (hasFDerivAt_const y a)
    have hP := hCψ.mul hG
    have hQ := hCX.mul (hasFDerivAt_const y a)
    have hF := ((Complex.imCLM.hasFDerivAt.comp a hP).mul_const (1 / 2 : ℝ)).sub
      (Complex.imCLM.hasFDerivAt.comp a hQ)
    have hF' : HasFDerivAt (fun z =>
        (starRingEnd ℂ (ψ z) * fderiv ℝ ψ z y).im / 2 - (starRingEnd ℂ (X z) * y).im) _ a :=
      hF.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun z => by
        simp only [Pi.sub_apply, Function.comp_apply, Pi.mul_apply, Complex.imCLM_apply]; ring))
    rw [hF'.fderiv]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, Complex.imCLM_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul, Complex.add_im,
      C]
    simp only [zero_add, mul_zero, Complex.zero_im]
    rw [mul_comm ((fderiv ℝ ψ a) y), mul_comm y]
    ring
  have hsymm : ∀ a, IsSymmSndFDerivAt ℝ ψ a := fun a =>
    (hψ.contDiffAt).isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  have hclosed : ∀ a x y, fderiv ℝ σf a x y = fderiv ℝ σf a y x := by
    intro a x y
    rw [hderiv, hderiv, hsymm a x y]
    have e1 := lrc_area_map_map (fderiv ℝ ψ a) x y
    have e2 := lrc_area_map_map (fderiv ℝ ψ a) y x
    have e3 := lrc_area_trace (fderiv ℝ X a) x y
    have e4 : (starRingEnd ℂ y * x).im = -(starRingEnd ℂ x * y).im := by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    rw [e4] at e2
    rw [← h a] at e3
    linarith
  obtain ⟨g, hg, hgd⟩ := NewtonCartan.contDiff_primitive_of_closed_oneForm σf hσf hclosed
  exact ⟨g, hg, fun z v => by rw [(hgd z).fderiv, hσapp]⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open scoped ContDiff

theorem solution (ψ X : ℂ → ℂ) (hψ : ContDiff ℝ ∞ ψ)
    (hX : ContDiff ℝ ∞ X)
    (h : ∀ z, LinearMap.det (fderiv ℝ ψ z : ℂ →ₗ[ℝ] ℂ) =
      LinearMap.trace ℝ ℂ (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ)) :
    ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ ∀ z v, fderiv ℝ g z v =
      (starRingEnd ℂ (ψ z) * fderiv ℝ ψ z v).im / 2 - (starRingEnd ℂ (X z) * v).im :=
  exists_contDiff_fderiv_eq_im_conj_sub_aux ψ X hψ hX h
