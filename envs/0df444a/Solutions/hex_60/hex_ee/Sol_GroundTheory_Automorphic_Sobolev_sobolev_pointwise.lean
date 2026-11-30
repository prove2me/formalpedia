-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.sobolev_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T18:53:45.277735+00:00
-- url     : https://prove2.me/submissions/43d4ee04-78e2-4858-8e62-98427fda5ddf

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_77.hex_88.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCutoff
import Definitions.hex_ca.hex_87.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoGarding
import Theorems.hex_7b.hex_85.Thm_GroundTheory_Automorphic_Sobolev_integral_hsD_sq
import Theorems.hex_72.hex_3d.Thm_GroundTheory_Automorphic_Sobolev_integrable_fourier_weight
import Theorems.hex_02.hex_a8.Thm_GroundTheory_Automorphic_Sobolev_integrable_inv_one_add_weight
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_add
import Theorems.hex_a9.hex_c0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_add
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_39.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_IsEllipticAt_add
import Theorems.hex_8e.hex_bc.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_add
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_0f.hex_c5.Thm_GroundTheory_Automorphic_Sobolev_OpBound_add
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_53.hex_d0.Thm_GroundTheory_Automorphic_Sobolev_l2Norm_eq_sqrt_integral_sq
import Theorems.hex_81.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_l2Norm_nonneg_alt
import Theorems.hex_16.hex_8f.Thm_GroundTheory_Automorphic_Sobolev_memLp_two_of_continuous_hasCompactSupport
import Theorems.hex_78.hex_b8.Thm_GroundTheory_Automorphic_Sobolev_pdT_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply


section
namespace GroundTheory.Automorphic.Sobolev
open MeasureTheory SchwartzMap LineDeriv FourierTransform Real
open scoped ContDiff
noncomputable section
variable {n : ℕ}
section Plancherel
variable {v : EuclideanSpace ℝ (Fin n) → ℂ}
end Plancherel
section Symbol
variable {m : ℕ} {A : Finset (Fin n → ℕ)} {a : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ}
end Symbol
section Helpers
variable {v : EuclideanSpace ℝ (Fin n) → ℂ}
private theorem continuous_pdT' (hv : ContDiff ℝ ∞ v) {k : ℕ} (J : Fin k → Fin n) :
    Continuous (pdT J v) :=
  (continuous_eval_const _).comp (hv.continuous_iteratedFDeriv (by exact_mod_cast le_top))
private theorem pdT_eq_zero' {k : ℕ} (J : Fin k → Fin n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ tsupport v) : pdT J v x = 0 := by
  have : iteratedFDeriv ℝ k v x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_iteratedFDeriv_subset k h)
  rw [pdT_apply, this, zero_apply]
private theorem continuous_hsD' (hv : ContDiff ℝ ∞ v) (k : ℕ) : Continuous (hsD k v) :=
  Real.continuous_sqrt.comp (continuous_finsetSum _ fun J _ ↦ (continuous_pdT' hv J).norm.pow 2)
private theorem hsD_eq_zero' (k : ℕ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ tsupport v) :
    hsD k v x = 0 := by
  simp [hsD, pdT_eq_zero' _ hx]
private theorem memLp_hsD' (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (k : ℕ) :
    MemLp (hsD k v) 2 volume :=
  memLp_two_of_continuous_hasCompactSupport (continuous_hsD' hv k) (hvc.mono' fun x hx ↦ by
    by_contra h
    exact hx (hsD_eq_zero' k h))
end Helpers
section Estimate
variable {m : ℕ} {A : Finset (Fin n → ℕ)} {a : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ}
end Estimate
section Pointwise
variable {v : EuclideanSpace ℝ (Fin n) → ℂ}
private theorem le_sqrt_of_forall_le {X a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t > 0, X ≤ (t * a + t⁻¹ * b) / 2) : X ≤ Real.sqrt (a * b) := by
  rcases ha.eq_or_lt with ha0 | hapos
  · subst ha0
    rw [zero_mul, Real.sqrt_zero]
    by_contra hX
    push Not at hX
    have ht : 0 < b / X + 1 := by positivity
    have h1 := h (b / X + 1) ht
    rw [mul_zero, zero_add] at h1
    have h2 : (b / X + 1)⁻¹ * b < X := by
      rw [inv_mul_lt_iff₀ ht, add_mul, div_mul_cancel₀ _ hX.ne', one_mul]
      linarith
    have h3 : 0 ≤ (b / X + 1)⁻¹ * b := by positivity
    linarith
  rcases hb.eq_or_lt with hb0 | hbpos
  · subst hb0
    rw [mul_zero, Real.sqrt_zero]
    by_contra hX
    push Not at hX
    have := h (X / a) (div_pos hX hapos)
    rw [mul_zero, add_zero, div_mul_cancel₀ _ hapos.ne'] at this
    linarith
  · set t := Real.sqrt (b / a)
    have ht : 0 < t := Real.sqrt_pos.2 (div_pos hbpos hapos)
    have h1 := h t ht
    have e1 : t * a = Real.sqrt (a * b) := by
      rw [show t * a = Real.sqrt (b / a) * Real.sqrt (a ^ 2) by
        rw [Real.sqrt_sq hapos.le], ← Real.sqrt_mul (div_nonneg hbpos.le hapos.le)]
      congr 1
      field_simp
    have ht2 : t ^ 2 = b / a := Real.sq_sqrt (div_nonneg hbpos.le hapos.le)
    have e2 : t⁻¹ * b = Real.sqrt (a * b) := by
      rw [← e1]
      have hb' : b = t ^ 2 * a := by rw [ht2]; field_simp
      rw [hb']
      field_simp
    rw [e1, e2] at h1
    linarith
end Pointwise
end
end GroundTheory.Automorphic.Sobolev
end

set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory SchwartzMap LineDeriv FourierTransform Real
open scoped ContDiff
noncomputable section
variable {n : ℕ}
variable {v : EuclideanSpace ℝ (Fin n) → ℂ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution : ∃ σ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ w : EuclideanSpace ℝ (Fin n) → ℂ,
    ContDiff ℝ ∞ w → HasCompactSupport w → ∀ x,
      ‖w x‖ ≤ C * (l2n (hsD 0 w) + l2n (hsD σ w)) := by
  set σ := n / 2 + 1
  have hσ : n < 2 * σ := by omega
  set W : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦ 1 + ((2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ σ
  have hWpos : ∀ ξ, 0 < W ξ := fun ξ ↦ by positivity
  set I₁ := ∫ ξ, (W ξ)⁻¹
  have hI₁int : Integrable (fun ξ ↦ (W ξ)⁻¹) := integrable_inv_one_add_weight hσ
  have hI₁ : 0 ≤ I₁ := integral_nonneg fun ξ ↦ (inv_pos.2 (hWpos ξ)).le
  refine ⟨σ, Real.sqrt I₁, Real.sqrt_nonneg _, fun w hw hwc x ↦ ?_⟩
  set φ := hwc.toSchwartzMap hw
  have hFw : ∀ ξ, (𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ = 𝓕 w ξ := fun ξ ↦
    congrFun (fourier_coe φ) ξ
  have hFint : Integrable (𝓕 w) := (𝓕 φ).integrable.congr (ae_of_all _ hFw)
  have hinv : w x = 𝓕⁻ (𝓕 w) x := by
    rw [hw.continuous.fourierInv_fourier_eq (φ.integrable) hFint]
  have hx1 : ‖w x‖ ≤ ∫ ξ, ‖𝓕 w ξ‖ := by
    rw [hinv, Real.fourierInv_eq]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only [Circle.norm_smul]
  set I₂ := ∫ ξ, W ξ * ‖𝓕 w ξ‖ ^ 2
  have hsq0 := integrable_fourier_weight hw hwc 0
  have hsqσ := integrable_fourier_weight hw hwc σ
  have hWint : Integrable (fun ξ ↦ W ξ * ‖𝓕 w ξ‖ ^ 2) := by
    refine (hsq0.add hsqσ).congr (ae_of_all _ fun ξ ↦ ?_)
    simp only [W, Pi.add_apply, pow_zero, one_mul]
    ring
  have hI₂0 : 0 ≤ I₂ := integral_nonneg fun ξ ↦ mul_nonneg (hWpos ξ).le (sq_nonneg _)
  have hI₂ : I₂ = l2n (hsD 0 w) ^ 2 + l2n (hsD σ w) ^ 2 := by
    rw [l2Norm_eq_sqrt_integral_sq (memLp_hsD' hw hwc 0), l2Norm_eq_sqrt_integral_sq (memLp_hsD' hw hwc σ),
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), integral_hsD_sq hw hwc,
      integral_hsD_sq hw hwc, ← integral_add hsq0 hsqσ]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only [W, pow_zero, one_mul]
    ring
  have hamgm : ∫ ξ, ‖𝓕 w ξ‖ ≤ Real.sqrt (I₁ * I₂) := by
    refine le_sqrt_of_forall_le hI₁ hI₂0 fun t ht ↦ ?_
    have hR : Integrable (fun ξ ↦ (t * (W ξ)⁻¹ + t⁻¹ * (W ξ * ‖𝓕 w ξ‖ ^ 2)) / 2) :=
      ((hI₁int.const_mul t).add (hWint.const_mul t⁻¹)).div_const 2
    have hpt : ∀ ξ, ‖𝓕 w ξ‖ ≤ (t * (W ξ)⁻¹ + t⁻¹ * (W ξ * ‖𝓕 w ξ‖ ^ 2)) / 2 := fun ξ ↦ by
      have hW := hWpos ξ
      have key : (t * (W ξ)⁻¹ + t⁻¹ * (W ξ * ‖𝓕 w ξ‖ ^ 2)) / 2 - ‖𝓕 w ξ‖ =
          (t - W ξ * ‖𝓕 w ξ‖) ^ 2 / (2 * t * W ξ) := by
        field_simp
        ring
      have : 0 ≤ (t - W ξ * ‖𝓕 w ξ‖) ^ 2 / (2 * t * W ξ) := by positivity
      linarith
    calc ∫ ξ, ‖𝓕 w ξ‖ ≤ ∫ ξ, (t * (W ξ)⁻¹ + t⁻¹ * (W ξ * ‖𝓕 w ξ‖ ^ 2)) / 2 :=
          integral_mono hFint.norm hR hpt
      _ = (t * I₁ + t⁻¹ * I₂) / 2 := by
          rw [integral_div, integral_add (hI₁int.const_mul t) (hWint.const_mul t⁻¹),
            integral_const_mul, integral_const_mul]
  have hs : Real.sqrt I₂ ≤ l2n (hsD 0 w) + l2n (hsD σ w) := by
    rw [hI₂, Real.sqrt_le_left (add_nonneg (l2Norm_nonneg_alt _) (l2Norm_nonneg_alt _))]
    have h0 := l2Norm_nonneg_alt (hsD 0 w)
    have hσ' := l2Norm_nonneg_alt (hsD σ w)
    nlinarith
  calc ‖w x‖ ≤ ∫ ξ, ‖𝓕 w ξ‖ := hx1
    _ ≤ Real.sqrt (I₁ * I₂) := hamgm
    _ = Real.sqrt I₁ * Real.sqrt I₂ := Real.sqrt_mul hI₁ _
    _ ≤ Real.sqrt I₁ * (l2n (hsD 0 w) + l2n (hsD σ w)) :=
        mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
end GroundTheory.Automorphic.Sobolev
