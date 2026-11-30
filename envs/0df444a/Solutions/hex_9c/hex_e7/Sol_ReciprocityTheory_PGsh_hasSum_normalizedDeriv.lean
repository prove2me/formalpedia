-- Prove2me | solution 1 for ReciprocityTheory.PGsh.hasSum_normalizedDeriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:32:16.515871+00:00
-- url     : https://prove2.me/submissions/96df6dd2-81d9-4db8-8ce8-2f4da774ccbf

import Mathlib
import Definitions.hex_ed.hex_34.Def_ReciprocityTheory_DualLattices_HasSumNormalizedDeriv
import Theorems.hex_8f.hex_c0.Thm_ReciprocityTheory_PGsh_qParam_one_pow_eq_cexp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane hiding I
open Complex Filter Function
open scoped Real Manifold Topology
open ReciprocityTheory ReciprocityTheory.PGsh
local notation "𝕢" => Periodic.qParam
namespace ReciprocityTheory.PGsh
theorem _root_.solution {F : ℍ → ℂ} {c : ℕ → ℂ}
    (hF : ∀ τ : ℍ, HasSum (fun m ↦ c m • 𝕢 1 τ ^ m) (F τ)) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ ((m : ℂ) * c m) • 𝕢 1 τ ^ m)
      (Derivative.normalizedDerivOfComplex F τ) := by
  set y0 : ℝ := τ.im / 2 with hy0
  have hy0pos : 0 < y0 := by have := τ.im_pos; positivity
  have hy0lt : y0 < τ.im := by have := τ.im_pos; rw [hy0]; linarith
  let τ0 : ℍ := ⟨(y0 : ℂ) * I, by simpa using hy0pos⟩
  have hτ0im : (τ0 : ℂ).im = y0 := by simp [τ0]
  set r : ℝ := ‖𝕢 1 (τ0 : ℂ)‖ with hr
  have hsum : Summable (fun m : ℕ ↦ ‖c m‖ * r ^ m) := by
    have := (hF τ0).summable.norm
    refine this.congr fun m ↦ ?_
    rw [norm_smul, norm_pow]
  set U : Set ℂ := {z : ℂ | y0 < z.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hτU : (τ : ℂ) ∈ U := by simpa [hU] using hy0lt
  let G : ℕ → ℂ → ℂ := fun m z ↦ c m * cexp (2 * π * I * m * z)
  have hGd : ∀ m, DifferentiableOn ℂ (G m) U := fun m ↦ by
    intro z _
    exact (by fun_prop : Differentiable ℂ (G m)).differentiableAt.differentiableWithinAt
  have hGle : ∀ m (z : ℂ), z ∈ U → ‖G m z‖ ≤ ‖c m‖ * r ^ m := by
    intro m z hz
    simp only [G, norm_mul, ← qParam_one_pow_eq_cexp, norm_pow]
    gcongr
    rw [hr, Periodic.norm_qParam, Periodic.norm_qParam, Real.exp_le_exp, hτ0im]
    have : y0 < z.im := hz
    have := Real.pi_pos
    nlinarith
  have hmain := hasSum_deriv_of_summable_norm hsum hGd hUo hGle hτU
  have heq : (fun w : ℂ ↦ ∑' m, G m w) =ᶠ[𝓝 (τ : ℂ)] F ∘ ofComplex := by
    filter_upwards [hUo.mem_nhds hτU] with w hw
    have hw0 : 0 < w.im := lt_trans hy0pos hw
    simp only [comp_apply, ofComplex_apply_of_im_pos hw0]
    rw [← (hF ⟨w, hw0⟩).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    simp [G, qParam_one_pow_eq_cexp]
  rw [heq.deriv_eq] at hmain
  have hderiv : ∀ m, deriv (G m) τ = 2 * π * I * m * (c m * cexp (2 * π * I * m * τ)) := by
    intro m
    have h1 : HasDerivAt (fun z : ℂ ↦ 2 * π * I * m * z) (2 * π * I * m) (τ : ℂ) := by
      simpa using (hasDerivAt_id (τ : ℂ)).const_mul (2 * π * I * m)
    have h2 := (h1.cexp).const_mul (c m)
    rw [h2.deriv]
    ring
  simp only [hderiv] at hmain
  have hfin := hmain.mul_left (2 * π * I)⁻¹
  unfold Derivative.normalizedDerivOfComplex
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  refine hfin.congr_fun fun m ↦ ?_
  rw [smul_eq_mul, qParam_one_pow_eq_cexp]
  field_simp
end ReciprocityTheory.PGsh
