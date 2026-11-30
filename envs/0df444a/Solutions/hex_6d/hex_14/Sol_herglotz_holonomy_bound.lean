-- Prove2me | solution 1 for herglotz_holonomy_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:27:19.045798+00:00
-- url     : https://prove2.me/submissions/656ba3b9-ee02-4ed4-9e72-7b0b14295ced

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_43.hex_04.Thm_herglotz_normal_identity
public import Theorems.hex_37.hex_7a.Thm_herglotz_holonomy_estimate
public import Theorems.hex_2e.hex_a5.Thm_PalomarDirichlet_intervalIntegral_conj

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex
variable (F : ℂ → ℂ) (k : ℝ)
theorem _root_.solution {U : Set ℂ} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    {r : ℝ} (hr : ∀ θ : ℝ, (r : ℂ) * exp (θ * I) ∈ U) (a : CircFun) :
    let γ : ℝ → ℂ := fun θ => F (r * exp (θ * I))
    let u := herglotzWave k a
    let v := herglotzVec k a (γ 0)
    let Λ := ∫ θ in (0 : ℝ)..(2 * π), |k| / 2 * ‖dAng F r θ‖ * ‖u (γ θ)‖
    ‖v - holV F k r v‖ ≤ Λ ∧
      -(∫ θ in (0 : ℝ)..(2 * π), conj (u (γ θ)) *
          (fderiv ℝ u (γ θ) (-I * dAng F r θ) - I * fderiv ℝ u (γ θ) (dAng F r θ))).re -
        2 * Λ ^ 2 ≤ 2 * (⟪v, holV F k r v⟫_ℂ).im := by
  intro γ u v Λ
  obtain ⟨h1, h2⟩ := herglotz_holonomy_estimate F k hU hF hr a
  refine ⟨h1, ?_⟩
  set Y : ℝ → ℂ := fun θ => conj (u (γ θ)) *
    (fderiv ℝ u (γ θ) (-I * dAng F r θ) - I * fderiv ℝ u (γ θ) (dAng F r θ)) with hY
  have hX : ∀ θ, -(I * k / 2) * conj (dAng F r θ) * herglotzWave k a (γ θ) *
      conj (herglotzVec k a (γ θ) 0) = I / 2 * conj (Y θ) := by
    intro θ
    have hn := herglotz_normal_identity k a (γ θ) (dAng F r θ)
    have hN : fderiv ℝ u (γ θ) (-I * dAng F r θ) - I * fderiv ℝ u (γ θ) (dAng F r θ) =
        -(k * dAng F r θ * herglotzVec k a (γ θ) 0) := by
      rw [← hn]; ring
    simp only [hY, hN, map_mul, map_neg, Complex.conj_conj, Complex.conj_ofReal]
    ring
  have hint : (∫ θ in (0 : ℝ)..(2 * π), -(I * k / 2) * conj (dAng F r θ) *
      herglotzWave k a (γ θ) * conj (herglotzVec k a (γ θ) 0)) =
        I / 2 * conj (∫ θ in (0 : ℝ)..(2 * π), Y θ) := by
    simp_rw [hX]
    rw [intervalIntegral.integral_const_mul, intervalIntegral_conj]
  have him : (I / 2 * conj (∫ θ in (0 : ℝ)..(2 * π), Y θ)).im =
      (∫ θ in (0 : ℝ)..(2 * π), Y θ).re / 2 := by
    simp [Complex.mul_im]
    ring
  rw [hint, him] at h2
  simp only [hY] at h2 ⊢
  linarith
