-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.GaussOne.fourier_gaussian_real_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T14:00:06.100086+00:00
-- url     : https://prove2.me/submissions/3dbd4adb-f6da-421f-bb64-9bd0ae9825fe

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_7a.hex_8b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SimultaneousNormalFormMajorant
import Definitions.hex_87.hex_36.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RealGaussianFourierTransform
import Theorems.hex_76.hex_ca.Thm_GlobalTheory_CompanionTheory_SW_GaussOne_beta_re
import Theorems.hex_f8.hex_53.Thm_GlobalTheory_CompanionTheory_SW_GaussOne_beta_inv
import Theorems.hex_2f.hex_b8.Thm_GlobalTheory_CompanionTheory_SW_GaussOne_norm_half
import Theorems.hex_a5.hex_6a.Thm_GlobalTheory_CompanionTheory_SW_GaussOne_half_mul
import Theorems.hex_bf.hex_6a.Thm_GlobalTheory_CompanionTheory_SW_GaussOne_subst
import Theorems.hex_78.hex_de.Thm_GlobalTheory_CompanionTheory_SW_GaussOne_quad
import Theorems.hex_bd.hex_58.Thm_GlobalTheory_CompanionTheory_SW_GaussOne_lin
import Theorems.hex_ce.hex_9b.Thm_GlobalTheory_CompanionTheory_SW_GaussOne_det_scale
import Theorems.hex_fb.hex_e9.Thm_GlobalTheory_CompanionTheory_SW_Diag_simultaneous_normal_form_majorant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.GaussOne
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.SW.GaussOne
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S P : Matrix ι ι ℝ), S.IsSymm → S.det ≠ 0 → P.PosDef → P * S⁻¹ * P = S → ∃ c : ℂ → ℂ, ∀ τ : ℂ, 0 < τ.im → ‖c τ‖ = (Real.sqrt ‖τ‖ ^ Fintype.card ι)⁻¹ ∧ c τ * c (-τ⁻¹) = 1 ∧ Integrable (fun x : ι → ℝ => Complex.exp ((Real.pi : ℂ) * Complex.I * (τ.re : ℂ) * ((x ⬝ᵥ (S *ᵥ x) : ℝ) : ℂ) - (Real.pi : ℂ) * (τ.im : ℂ) * ((x ⬝ᵥ (P *ᵥ x) : ℝ) : ℂ))) ∧ ∀ y : ι → ℝ, ((Real.sqrt |S.det| : ℝ) : ℂ) * ∫ x : ι → ℝ, Complex.exp ((Real.pi : ℂ) * Complex.I * (τ.re : ℂ) * ((x ⬝ᵥ (S *ᵥ x) : ℝ) : ℂ) - (Real.pi : ℂ) * (τ.im : ℂ) * ((x ⬝ᵥ (P *ᵥ x) : ℝ) : ℂ)) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((x ⬝ᵥ (S *ᵥ y) : ℝ) : ℂ)) = c τ * Complex.exp ((Real.pi : ℂ) * Complex.I * ((-τ⁻¹).re : ℂ) * ((y ⬝ᵥ (S *ᵥ y) : ℝ) : ℂ) - (Real.pi : ℂ) * ((-τ⁻¹).im : ℂ) * ((y ⬝ᵥ (P *ᵥ y) : ℝ) : ℂ)) := by
  intro ι _ _ S P hS hdet hP hPS
  obtain ⟨g, e, hg, he, hgP, hgS⟩ := GlobalTheory.CompanionTheory.SW.Diag.simultaneous_normal_form_majorant ι S P hS hdet hP hPS
  refine ⟨fun τ => ∏ i, ((beta τ (e i))⁻¹) ^ (1 / 2 : ℂ), fun τ hτ => ?_⟩
  have hτ0 : τ ≠ 0 := by
    rintro rfl
    simp at hτ
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hBre : ∀ i, 0 < ((Real.pi : ℂ) * beta τ (e i)).re := fun i => by
    rw [Complex.re_ofReal_mul, beta_re]
    exact mul_pos Real.pi_pos hτ
  have hcont : ∀ A : Matrix ι ι ℝ, Continuous fun x : ι → ℝ => ((x ⬝ᵥ (A *ᵥ x) : ℝ) : ℂ) := by
    intro A
    apply Complex.continuous_ofReal.comp
    fun_prop
  have hG : Continuous fun x : ι → ℝ => Complex.exp ((Real.pi : ℂ) * Complex.I * (τ.re : ℂ) *
      ((x ⬝ᵥ (S *ᵥ x) : ℝ) : ℂ) - (Real.pi : ℂ) * (τ.im : ℂ) * ((x ⬝ᵥ (P *ᵥ x) : ℝ) : ℂ)) :=
    Complex.continuous_exp.comp
      ((continuous_const.mul (hcont S)).sub (continuous_const.mul (hcont P)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [norm_prod]
    rw [Finset.prod_congr rfl fun i _ => norm_half τ (he i), Finset.prod_const, inv_pow]
    rfl
  · show (∏ i, ((beta τ (e i))⁻¹) ^ (1 / 2 : ℂ)) *
      (∏ i, ((beta (-τ⁻¹) (e i))⁻¹) ^ (1 / 2 : ℂ)) = 1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [beta_inv hτ0 (he i)]
    exact half_mul (by rw [beta_re]; exact hτ)
  · apply (subst g hg _ hG).1
    have h := GaussianFourier.integrable_cexp_neg_sum_mul_add hBre (fun _ => 0)
    refine h.congr (Filter.Eventually.of_forall fun u => ?_)
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
    rw [quad hgS hgP]
  · intro y
    obtain ⟨v, rfl⟩ : ∃ v, g *ᵥ v = y := ⟨g⁻¹ *ᵥ y, by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv g (isUnit_iff_ne_zero.2 hg),
        Matrix.one_mulVec]⟩
    have hL : Continuous fun x : ι → ℝ =>
        ((x ⬝ᵥ (S *ᵥ (g *ᵥ v)) : ℝ) : ℂ) := by
      apply Complex.continuous_ofReal.comp
      fun_prop
    have hFc : Continuous fun x : ι → ℝ => Complex.exp ((Real.pi : ℂ) * Complex.I * (τ.re : ℂ) *
          ((x ⬝ᵥ (S *ᵥ x) : ℝ) : ℂ) - (Real.pi : ℂ) * (τ.im : ℂ) *
          ((x ⬝ᵥ (P *ᵥ x) : ℝ) : ℂ)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((x ⬝ᵥ (S *ᵥ (g *ᵥ v)) : ℝ) : ℂ)) :=
      hG.mul (Complex.continuous_exp.comp (continuous_const.mul hL))
    have h2 := (subst g hg _ hFc).2
    have h3 : ∫ u : ι → ℝ, Complex.exp ((Real.pi : ℂ) * Complex.I * (τ.re : ℂ) *
          (((g *ᵥ u) ⬝ᵥ (S *ᵥ (g *ᵥ u)) : ℝ) : ℂ) - (Real.pi : ℂ) * (τ.im : ℂ) *
          (((g *ᵥ u) ⬝ᵥ (P *ᵥ (g *ᵥ u)) : ℝ) : ℂ)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((g *ᵥ u) ⬝ᵥ (S *ᵥ (g *ᵥ v)) : ℝ) : ℂ))
        = ∏ i, (((Real.pi : ℂ) / ((Real.pi : ℂ) * beta τ (e i))) ^ (1 / 2 : ℂ) *
            Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (e i : ℂ) * (v i : ℂ)) ^ 2 /
              (4 * ((Real.pi : ℂ) * beta τ (e i))))) := by
      rw [← GaussianFourier.integral_cexp_neg_sum_mul_add hBre]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      simp only
      rw [← Complex.exp_add, quad hgS hgP, lin hgS]
    rw [h3] at h2
    have hd : (|g.det| : ℝ) ≠ 0 := abs_ne_zero.2 hg
    have hI : ∫ x : ι → ℝ, Complex.exp ((Real.pi : ℂ) * Complex.I * (τ.re : ℂ) *
          ((x ⬝ᵥ (S *ᵥ x) : ℝ) : ℂ) - (Real.pi : ℂ) * (τ.im : ℂ) *
          ((x ⬝ᵥ (P *ᵥ x) : ℝ) : ℂ)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((x ⬝ᵥ (S *ᵥ (g *ᵥ v)) : ℝ) : ℂ))
        = ((|g.det| : ℝ) : ℂ) * ∏ i, (((Real.pi : ℂ) / ((Real.pi : ℂ) * beta τ (e i))) ^ (1 / 2 : ℂ) *
            Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (e i : ℂ) * (v i : ℂ)) ^ 2 /
              (4 * ((Real.pi : ℂ) * beta τ (e i))))) := by
      have hu : ((|g.det| : ℝ) : ℂ) * ((|g.det|⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hd, Complex.ofReal_one]
      rw [h2, ← mul_assoc ((|g.det| : ℝ) : ℂ), hu, one_mul]
    have hs : ((Real.sqrt |S.det| : ℝ) : ℂ) * ((|g.det| : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, det_scale he hgS, Complex.ofReal_one]
    rw [hI, ← mul_assoc ((Real.sqrt |S.det| : ℝ) : ℂ), hs, one_mul,
      Finset.prod_mul_distrib, quad hgS hgP (-τ⁻¹) v]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [div_mul_cancel_left₀ hpi]
    · rw [← Complex.exp_sum, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hb0 : beta τ (e i) ≠ 0 := by
        intro h0
        have := beta_re τ (e := e i)
        rw [h0] at this
        simp at this
        exact hτ.ne this
      have he2 : ((e i : ℝ) : ℂ) ^ 2 = 1 := by
        rcases he i with h | h <;> simp [h]
      rw [beta_inv hτ0 (he i), mul_pow, mul_pow, mul_pow, Complex.I_sq, he2]
      field_simp
      ring
end GlobalTheory.CompanionTheory.SW.GaussOne
