-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.hsD_le_of_sobolev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T21:37:37.771846+00:00
-- url     : https://prove2.me/submissions/06e3a4ec-a141-4378-bc2c-b72801b13f21

import Mathlib
import Definitions.hex_1e.hex_cb.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoSeries
import Definitions.hex_42.hex_24.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoStep
import Definitions.hex_ca.hex_87.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoGarding
import Definitions.hex_97.hex_39.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoelliptic
import Theorems.hex_43.hex_02.Thm_GroundTheory_Automorphic_Sobolev_l2Norm_sqrt_sum_derivative_cutoff_power_le
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_71.hex_35.Thm_GroundTheory_Automorphic_Sobolev_contDiff_pdT
import Theorems.hex_f5.hex_84.Thm_GroundTheory_Automorphic_Sobolev_contDiff_weight
import Theorems.hex_26.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_continuous_hsD
import Theorems.hex_84.hex_34.Thm_GroundTheory_Automorphic_Sobolev_dT_eventuallyEq_zero_of_not_mem_tsupport
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_f4.hex_55.Thm_GroundTheory_Automorphic_Sobolev_hsD_eq_zero_of_eventuallyEq_zero
import Theorems.hex_9c.hex_a1.Thm_GroundTheory_Automorphic_Sobolev_l2Norm_sqrt_sum_sq_eq
import Theorems.hex_16.hex_8f.Thm_GroundTheory_Automorphic_Sobolev_memLp_two_of_continuous_hasCompactSupport
import Theorems.hex_0c.hex_05.Thm_GroundTheory_Automorphic_Sobolev_sqrt_sum_sq_add_le
import Theorems.hex_48.hex_28.Thm_GroundTheory_Automorphic_Sobolev_sqrt_sum_sq_const_mul
import Theorems.hex_7e.hex_e8.Thm_GroundTheory_Automorphic_Sobolev_sqrt_sum_sq_mono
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



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory Finset
open scoped ContDiff
noncomputable section
variable {n : ℕ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {u : EuclideanSpace ℝ (Fin n) → ℂ} (hu : ContDiff ℝ ∞ u)
    (hu_c : HasCompactSupport u) {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (h01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) {K : ℝ} (hK0 : 0 ≤ K) {L₀ : ℕ}
    (hK : ∀ (s i : ℕ) (x : EuclideanSpace ℝ (Fin n)), i ≤ L₀ → i ≤ s →
      hsD i (fun y ↦ ((χ y : ℂ)) ^ s) x ≤ K * (s : ℝ) ^ i * χ x ^ (s - i))
    {σ : ℕ} (hσL : σ ≤ L₀) {CS : ℝ} (hCS : 0 ≤ CS)
    (hsob : ∀ w : EuclideanSpace ℝ (Fin n) → ℂ, ContDiff ℝ ∞ w → HasCompactSupport w →
      ∀ x, ‖w x‖ ≤ CS * (l2n (hsD 0 w) + l2n (hsD σ w)))
    (k : ℕ) {y : EuclideanSpace ℝ (Fin n)} (hy : χ y = 1) :
    hsD k u y ≤ CS * ((∑ ij ∈ antidiagonal 0, (Nat.choose 0 ij.1 : ℝ) *
        (K * ((k + σ : ℕ) : ℝ) ^ ij.1) * wN χ u (ij.2 + k)) +
      ∑ ij ∈ antidiagonal σ, (σ.choose ij.1 : ℝ) * (K * ((k + σ : ℕ) : ℝ) ^ ij.1) *
        wN χ u (ij.2 + k)) := by
  set s := k + σ with hs
  set w : (Fin k → Fin n) → EuclideanSpace ℝ (Fin n) → ℂ :=
    fun I z ↦ ((χ z : ℂ)) ^ s * pdT I u z with hw
  have hwC : ∀ I, ContDiff ℝ ∞ (w I) := fun I ↦ (contDiff_weight hχ s).mul (contDiff_pdT hu I)
  have hwc : ∀ I, HasCompactSupport (w I) := by
    intro I
    refine HasCompactSupport.intro hu_c fun x hx ↦ ?_
    have := (dT_eventuallyEq_zero_of_not_mem_tsupport hx (fun l ↦ ev (I l))).self_of_nhds
    simp only [hw, pdT]
    rw [this, mul_zero]
  have mem : ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ}, Continuous f →
      (∀ x, x ∉ tsupport u → f x = 0) → MemLp f 2 volume := fun hc hz ↦
    memLp_two_of_continuous_hasCompactSupport hc (HasCompactSupport.intro hu_c hz)
  have memh : ∀ j I, MemLp (hsD j (w I)) 2 volume := fun j I ↦
    memLp_two_of_continuous_hasCompactSupport (continuous_hsD (hwC I) j) (by
      refine HasCompactSupport.intro (hwc I) fun x hx ↦ ?_
      exact hsD_eq_zero_of_eventuallyEq_zero (notMem_tsupport_iff_eventuallyEq.1 hx) j)
  have hpt : ∀ I, ‖pdT I u y‖ ≤ CS * (l2n (hsD 0 (w I)) + l2n (hsD σ (w I))) := by
    intro I
    have h := hsob (w I) (hwC I) (hwc I) y
    simp only [hw, hy, Complex.ofReal_one, one_pow, one_mul] at h
    exact h
  have e0 : l2n (fun x ↦ Real.sqrt (∑ I : Fin k → Fin n, hsD 0 (w I) x ^ 2)) =
      Real.sqrt (∑ I : Fin k → Fin n, l2n (hsD 0 (w I)) ^ 2) :=
    l2Norm_sqrt_sum_sq_eq _ fun I ↦ memh 0 I
  have eσ : l2n (fun x ↦ Real.sqrt (∑ I : Fin k → Fin n, hsD σ (w I) x ^ 2)) =
      Real.sqrt (∑ I : Fin k → Fin n, l2n (hsD σ (w I)) ^ 2) :=
    l2Norm_sqrt_sum_sq_eq _ fun I ↦ memh σ I
  have h0 := l2Norm_sqrt_sum_derivative_cutoff_power_le hu hu_c hχ h01 hK0 hK (k := k) (s := s) (j := 0)
    (Nat.zero_le _) (by omega)
  have hσ := l2Norm_sqrt_sum_derivative_cutoff_power_le hu hu_c hχ h01 hK0 hK (k := k) (s := s) (j := σ)
    hσL (by omega)
  calc hsD k u y = Real.sqrt (∑ I : Fin k → Fin n, ‖pdT I u y‖ ^ 2) := rfl
    _ ≤ Real.sqrt (∑ I : Fin k → Fin n,
          (CS * (l2n (hsD 0 (w I)) + l2n (hsD σ (w I)))) ^ 2) :=
        sqrt_sum_sq_mono fun I ↦ ⟨norm_nonneg _, hpt I⟩
    _ = CS * Real.sqrt (∑ I : Fin k → Fin n, (l2n (hsD 0 (w I)) + l2n (hsD σ (w I))) ^ 2) := by
        rw [sqrt_sum_sq_const_mul, abs_of_nonneg hCS]
    _ ≤ CS * (Real.sqrt (∑ I : Fin k → Fin n, l2n (hsD 0 (w I)) ^ 2) +
          Real.sqrt (∑ I : Fin k → Fin n, l2n (hsD σ (w I)) ^ 2)) :=
        mul_le_mul_of_nonneg_left (sqrt_sum_sq_add_le _ _) hCS
    _ ≤ _ := by
        rw [← e0, ← eσ]
        exact mul_le_mul_of_nonneg_left (add_le_add h0 hσ) hCS
end GroundTheory.Automorphic.Sobolev
