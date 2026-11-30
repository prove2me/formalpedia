-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.integral_hsD_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:35:27.24967+00:00
-- url     : https://prove2.me/submissions/e5c2a855-6781-43de-beed-9204251af4f7

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_77.hex_88.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCutoff
import Definitions.hex_ca.hex_87.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoGarding
import Theorems.hex_14.hex_98.Thm_GroundTheory_Automorphic_Sobolev_pdT_eq_iteratedLineDerivOp
import Theorems.hex_56.hex_38.Thm_GroundTheory_Automorphic_Sobolev_integrable_norm_sq_schwartz
import Theorems.hex_35.hex_75.Thm_GroundTheory_Automorphic_Sobolev_norm_sq_fourier_pdT
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_d9.hex_0c.Thm_GroundTheory_Automorphic_Sobolev_hsD_sq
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
private theorem sum_prod_eq_pow {k : ℕ} (c : Fin n → ℝ) :
    ∑ J : Fin k → Fin n, ∏ l, c (J l) = (∑ i, c i) ^ k := by
  have h := Finset.prod_univ_sum (fun _ : Fin k ↦ (Finset.univ : Finset (Fin n)))
    (fun _ i ↦ c i)
  rw [Fintype.piFinset_univ] at h
  rw [← h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
private theorem sum_sq_eq_norm_sq (ξ : EuclideanSpace ℝ (Fin n)) : ∑ i, ξ i ^ 2 = ‖ξ‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp
end Plancherel
section Symbol
variable {m : ℕ} {A : Finset (Fin n → ℕ)} {a : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ}
end Symbol
section Helpers
variable {v : EuclideanSpace ℝ (Fin n) → ℂ}
end Helpers
section Estimate
variable {m : ℕ} {A : Finset (Fin n → ℕ)} {a : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ}
end Estimate
section Pointwise
variable {v : EuclideanSpace ℝ (Fin n) → ℂ}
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
theorem _root_.solution (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (q : ℕ) :
    ∫ x, hsD q v x ^ 2 = ∫ ξ, ((2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ q * ‖𝓕 v ξ‖ ^ 2 := by
  set φ := hvc.toSchwartzMap hv
  have hφ : ∀ ξ, (𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ = 𝓕 v ξ := fun ξ ↦
    congrFun (fourier_coe φ) ξ
  simp_rw [hsD_sq]
  rw [integral_finsetSum _ fun J _ ↦ ?_]
  swap
  · simp_rw [pdT_eq_iteratedLineDerivOp hv hvc]
    exact integrable_norm_sq_schwartz _
  have h1 : ∀ J : Fin q → Fin n, ∫ x, ‖pdT J v x‖ ^ 2 =
      ∫ ξ, (∏ l, (2 * π) ^ 2 * ξ (J l) ^ 2) * ‖𝓕 φ ξ‖ ^ 2 := fun J ↦ by
    have e : (fun x ↦ ‖pdT J v x‖ ^ 2) = fun x ↦ ‖(∂^{fun l ↦ ev (J l)} φ) x‖ ^ 2 :=
      funext fun x ↦ by rw [pdT_eq_iteratedLineDerivOp hv hvc]
    rw [e, ← integral_norm_sq_fourier]
    simp_rw [norm_sq_fourier_pdT]
  simp_rw [h1]
  rw [← integral_finsetSum _ fun J _ ↦ ?_]
  swap
  · have := integrable_norm_sq_schwartz (𝓕 (∂^{fun l ↦ ev (J l)} φ))
    simpa only [norm_sq_fourier_pdT] using this
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp only
  rw [← Finset.sum_mul, sum_prod_eq_pow (fun i ↦ (2 * π) ^ 2 * ξ i ^ 2), ← Finset.mul_sum,
    sum_sq_eq_norm_sq, hφ]
end GroundTheory.Automorphic.Sobolev
