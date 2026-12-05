-- Prove2me | solution 1 for FiniteEnergyPlane.fderiv_mul_eq_det_smul_of_im_conj_eq
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T23:55:30.056531+00:00
-- url     : https://prove2.me/submissions/89875e37-d0ed-4a1d-a824-bfe6e2072b29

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

open Metric Filter Topology

theorem fderiv_mul_eq_det_smul_of_im_conj_eq_aux (Y ψ φ : ℂ → ℂ) (c r : ℝ)
    (hψ : ContDiff ℝ 1 ψ)
    (hφ : ContDiff ℝ 1 φ) (hinv : ∀ ζ ∈ ball (0 : ℂ) r, ψ (φ ζ) = ζ)
    (hdet : ∀ ζ ∈ ball (0 : ℂ) r, 0 < LinearMap.det (fderiv ℝ ψ (φ ζ) : ℂ →ₗ[ℝ] ℂ))
    (h : ∀ ζ ∈ ball (0 : ℂ) r, ∀ v : ℂ, (starRingEnd ℂ (Y (φ ζ)) * v).im =
      c * (starRingEnd ℂ (ψ (φ ζ)) * fderiv ℝ ψ (φ ζ) v).im) :
    ∀ ζ ∈ ball (0 : ℂ) r, 0 < LinearMap.det (fderiv ℝ φ ζ : ℂ →ₗ[ℝ] ℂ) ∧
      fderiv ℝ φ ζ ((c : ℂ) * ζ) = LinearMap.det (fderiv ℝ φ ζ : ℂ →ₗ[ℝ] ℂ) • Y (φ ζ) := by
  intro ζ hζ
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hev : (ψ ∘ φ) =ᶠ[𝓝 ζ] id :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hζ) (fun x hx => hinv x hx)
  have hcomp : (fderiv ℝ ψ (φ ζ)).comp (fderiv ℝ φ ζ) = ContinuousLinearMap.id ℝ ℂ := by
    rw [← fderiv_comp ζ (hψd _) (hφd ζ), hev.fderiv_eq, fderiv_id]
  set P := fderiv ℝ ψ (φ ζ) with hP
  set L := fderiv ℝ φ ζ with hL
  have hPL : ∀ u, P (L u) = u := fun u => by
    have := congrArg (fun T : ℂ →L[ℝ] ℂ => T u) hcomp; simpa using this
  have hdetPL : LinearMap.det (P : ℂ →ₗ[ℝ] ℂ) * LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) = 1 := by
    rw [← LinearMap.det_comp]
    have : (P : ℂ →ₗ[ℝ] ℂ) ∘ₗ (L : ℂ →ₗ[ℝ] ℂ) = LinearMap.id := by
      ext u <;> simp [hPL]
    rw [this, LinearMap.det_id]
  have hPpos := hdet ζ hζ
  have hLpos : 0 < LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) := by
    by_contra H
    push_neg at H
    nlinarith
  refine ⟨hLpos, ?_⟩
  have hLinj : Function.Injective (L : ℂ →ₗ[ℝ] ℂ) := fun x y hxy => by
    have := congrArg P hxy; simpa [hPL] using this
  have hLsurj : Function.Surjective (L : ℂ →ₗ[ℝ] ℂ) := LinearMap.injective_iff_surjective.1 hLinj
  have key : ∀ u, (starRingEnd ℂ (L ((c : ℂ) * ζ) -
      LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) • Y (φ ζ)) * L u).im = 0 := by
    intro u
    rw [lrc_area_sub_left, lrc_area_map_map, lrc_area_smul_left, h ζ hζ, hinv ζ hζ, hPL]
    have hc : (starRingEnd ℂ ((c : ℂ) * ζ) * u).im = c * (starRingEnd ℂ ζ * u).im := by
      rw [← Complex.real_smul]; exact lrc_area_smul_left c ζ u
    rw [hc]; ring
  obtain ⟨u1, hu1⟩ := hLsurj 1
  obtain ⟨uI, huI⟩ := hLsurj Complex.I
  have h1 := key u1
  have hI := key uI
  simp only [ContinuousLinearMap.coe_coe] at hu1 huI
  rw [hu1] at h1
  rw [huI] at hI
  exact sub_eq_zero.1 (lrc_eq_zero_of_area _ h1 hI)

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric

theorem solution (Y ψ φ : ℂ → ℂ) (c r : ℝ) (hψ : ContDiff ℝ 1 ψ)
    (hφ : ContDiff ℝ 1 φ) (hinv : ∀ ζ ∈ ball (0 : ℂ) r, ψ (φ ζ) = ζ)
    (hdet : ∀ ζ ∈ ball (0 : ℂ) r, 0 < LinearMap.det (fderiv ℝ ψ (φ ζ) : ℂ →ₗ[ℝ] ℂ))
    (h : ∀ ζ ∈ ball (0 : ℂ) r, ∀ v : ℂ, (starRingEnd ℂ (Y (φ ζ)) * v).im =
      c * (starRingEnd ℂ (ψ (φ ζ)) * fderiv ℝ ψ (φ ζ) v).im) :
    ∀ ζ ∈ ball (0 : ℂ) r, 0 < LinearMap.det (fderiv ℝ φ ζ : ℂ →ₗ[ℝ] ℂ) ∧
      fderiv ℝ φ ζ ((c : ℂ) * ζ) = LinearMap.det (fderiv ℝ φ ζ : ℂ →ₗ[ℝ] ℂ) • Y (φ ζ) :=
  fderiv_mul_eq_det_smul_of_im_conj_eq_aux Y ψ φ c r hψ hφ hinv hdet h
