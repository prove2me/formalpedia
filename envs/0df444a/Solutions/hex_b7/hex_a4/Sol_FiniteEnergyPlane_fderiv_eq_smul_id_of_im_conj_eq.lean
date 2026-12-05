-- Prove2me | solution 1 for FiniteEnergyPlane.fderiv_eq_smul_id_of_im_conj_eq
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T00:00:07.136309+00:00
-- url     : https://prove2.me/submissions/62be04c9-216d-4e02-bfa1-f20f4e05526c

import Mathlib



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

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open Filter Topology

theorem fderiv_eq_smul_id_of_im_conj_eq_aux (Y ψ : ℂ → ℂ) (z₀ : ℂ) (c : ℝ)
    (hY : DifferentiableAt ℝ Y z₀) (hψ : ContDiff ℝ 1 ψ) (hψ0 : ψ z₀ = 0)
    (h : ∀ᶠ z in 𝓝 z₀, ∀ v : ℂ, (starRingEnd ℂ (Y z) * v).im =
      c * (starRingEnd ℂ (ψ z) * fderiv ℝ ψ z v).im) :
    fderiv ℝ Y z₀ = (c * LinearMap.det (fderiv ℝ ψ z₀ : ℂ →ₗ[ℝ] ℂ)) • ContinuousLinearMap.id ℝ ℂ := by
  set P := fderiv ℝ ψ z₀ with hP
  have hY0 : Y z₀ = 0 := by
    have := h.self_of_nhds
    apply lrc_eq_zero_of_area
    · rw [this 1, hψ0]; simp
    · rw [this Complex.I, hψ0]; simp
  have hBc : Continuous (fun p : ℂ × ℂ => (starRingEnd ℂ p.1 * p.2).im) :=
    Complex.continuous_im.comp ((Complex.continuous_conj.comp continuous_fst).mul continuous_snd)
  have hkey : ∀ u v, (starRingEnd ℂ (fderiv ℝ Y z₀ u) * v).im =
      c * (starRingEnd ℂ (P u) * P v).im := by
    intro u v
    have hline : Tendsto (fun t : ℝ => z₀ + t • u) (𝓝 0) (𝓝 z₀) := by
      have hc : Continuous (fun t : ℝ => z₀ + t • u) := by fun_prop
      simpa using hc.tendsto 0
    have h1 : HasDerivAt (fun t : ℝ => z₀ + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add z₀
    have hYd : HasDerivAt (fun t : ℝ => Y (z₀ + t • u)) (fderiv ℝ Y z₀ u) 0 := by
      have h2 : HasFDerivAt Y (fderiv ℝ Y z₀) (z₀ + (0 : ℝ) • u) := by
        simpa using hY.hasFDerivAt
      exact h2.comp_hasDerivAt 0 h1
    have hψd : HasDerivAt (fun t : ℝ => ψ (z₀ + t • u)) (P u) 0 := by
      have h2 : HasFDerivAt ψ P (z₀ + (0 : ℝ) • u) := by
        simpa using (hψ.differentiable (by simp) z₀).hasFDerivAt
      exact h2.comp_hasDerivAt 0 h1
    have hsY := hYd.tendsto_slope_zero
    have hsψ := hψd.tendsto_slope_zero
    simp only [zero_add, zero_smul, add_zero, hY0, hψ0, sub_zero] at hsY hsψ
    have hDψc : Tendsto (fun t : ℝ => fderiv ℝ ψ (z₀ + t • u) v) (𝓝[≠] 0) (𝓝 (P v)) := by
      have hc : Continuous (fun z => fderiv ℝ ψ z v) :=
        (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
      exact ((hc.tendsto z₀).comp hline).mono_left nhdsWithin_le_nhds
    have hL : Tendsto (fun t : ℝ => (starRingEnd ℂ (t⁻¹ • Y (z₀ + t • u)) * v).im) (𝓝[≠] 0)
        (𝓝 ((starRingEnd ℂ (fderiv ℝ Y z₀ u) * v).im)) :=
      (hBc.tendsto _).comp (hsY.prodMk_nhds tendsto_const_nhds)
    have hR : Tendsto (fun t : ℝ => c * (starRingEnd ℂ (t⁻¹ • ψ (z₀ + t • u)) *
        fderiv ℝ ψ (z₀ + t • u) v).im) (𝓝[≠] 0) (𝓝 (c * (starRingEnd ℂ (P u) * P v).im)) :=
      ((hBc.tendsto _).comp (hsψ.prodMk_nhds hDψc)).const_mul c
    have heq : (fun t : ℝ => (starRingEnd ℂ (t⁻¹ • Y (z₀ + t • u)) * v).im) =ᶠ[𝓝[≠] 0]
        (fun t : ℝ => c * (starRingEnd ℂ (t⁻¹ • ψ (z₀ + t • u)) *
          fderiv ℝ ψ (z₀ + t • u) v).im) := by
      filter_upwards [nhdsWithin_le_nhds (hline.eventually h)] with t ht
      rw [lrc_area_smul_left, lrc_area_smul_left, ht v]
      ring
    exact tendsto_nhds_unique (hL.congr' heq) hR
  apply ContinuousLinearMap.ext
  intro u
  apply sub_eq_zero.1
  apply lrc_eq_zero_of_area
  · rw [lrc_area_sub_left, hkey, lrc_area_map_map, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, lrc_area_smul_left]
    ring
  · rw [lrc_area_sub_left, hkey, lrc_area_map_map, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, lrc_area_smul_left]
    ring

end FiniteEnergyPlane

open FiniteEnergyPlane

open Filter Topology

theorem solution (Y ψ : ℂ → ℂ) (z₀ : ℂ) (c : ℝ)
    (hY : DifferentiableAt ℝ Y z₀) (hψ : ContDiff ℝ 1 ψ) (hψ0 : ψ z₀ = 0)
    (h : ∀ᶠ z in 𝓝 z₀, ∀ v : ℂ, (starRingEnd ℂ (Y z) * v).im =
      c * (starRingEnd ℂ (ψ z) * fderiv ℝ ψ z v).im) :
    fderiv ℝ Y z₀ = (c * LinearMap.det (fderiv ℝ ψ z₀ : ℂ →ₗ[ℝ] ℂ)) • ContinuousLinearMap.id ℝ ℂ :=
  fderiv_eq_smul_id_of_im_conj_eq_aux Y ψ z₀ c hY hψ hψ0 h
