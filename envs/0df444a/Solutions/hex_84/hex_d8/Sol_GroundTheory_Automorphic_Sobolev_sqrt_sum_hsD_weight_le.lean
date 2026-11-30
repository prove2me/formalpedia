-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.sqrt_sum_hsD_weight_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:27:56.822797+00:00
-- url     : https://prove2.me/submissions/53021fae-8073-4651-8322-2ab2455a00e6

import Mathlib
import Definitions.hex_b2.hex_0d.Def_GroundTheory_AutomorphicForms_PartialDifferential_SqrtSumPdTMulSubLe
import Definitions.hex_42.hex_24.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoStep
import Theorems.hex_f5.hex_84.Thm_GroundTheory_Automorphic_Sobolev_contDiff_weight
import Theorems.hex_de.hex_3d.Thm_GroundTheory_Automorphic_Sobolev_sqrt_sum_const_mul_hsD_pdT
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_71.hex_35.Thm_GroundTheory_Automorphic_Sobolev_contDiff_pdT
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_65.hex_85.Thm_GroundTheory_Automorphic_Sobolev_hsD_mul_le
import Theorems.hex_9f.hex_5c.Thm_GroundTheory_Automorphic_Sobolev_hsD_nonneg
import Theorems.hex_7e.hex_e8.Thm_GroundTheory_Automorphic_Sobolev_sqrt_sum_sq_mono
import Theorems.hex_4c.hex_2f.Thm_GroundTheory_Automorphic_Sobolev_sqrt_sum_sq_sum_le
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
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : ContDiff ℝ ∞ χ) (h01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    {K : ℝ} (hK0 : 0 ≤ K) {L₀ : ℕ}
    (hK : ∀ (s i : ℕ) (x : EuclideanSpace ℝ (Fin n)), i ≤ L₀ → i ≤ s →
      hsD i (fun y ↦ ((χ y : ℂ)) ^ s) x ≤ K * (s : ℝ) ^ i * χ x ^ (s - i))
    {k s j : ℕ} (hjL : j ≤ L₀) (hjs : j + k ≤ s) (x : EuclideanSpace ℝ (Fin n)) :
    Real.sqrt (∑ I : Fin k → Fin n, hsD j (fun y ↦ ((χ y : ℂ)) ^ s * pdT I u y) x ^ 2) ≤
      ∑ ij ∈ antidiagonal j, (j.choose ij.1 : ℝ) * (K * (s : ℝ) ^ ij.1) *
        (χ x ^ (ij.2 + k) * hsD (ij.2 + k) u x) := by
  have hw := contDiff_weight hχ s
  have hχ0 := (h01 x).1
  set c : ℕ × ℕ → ℝ := fun ij ↦ (j.choose ij.1 : ℝ) * (K * (s : ℝ) ^ ij.1) * χ x ^ (s - ij.1)
    with hc
  have hc0 : ∀ ij, 0 ≤ c ij := fun ij ↦ by simp only [hc]; positivity
  have hI : ∀ I : Fin k → Fin n, hsD j (fun y ↦ ((χ y : ℂ)) ^ s * pdT I u y) x ≤
      ∑ ij ∈ antidiagonal j, c ij * hsD ij.2 (pdT I u) x := by
    intro I
    refine (hsD_mul_le j hw (contDiff_pdT hu I) x).trans (Finset.sum_le_sum fun ij hij ↦ ?_)
    have h1 : ij.1 + ij.2 = j := mem_antidiagonal.1 hij
    have hb := hK s ij.1 x (by omega) (by omega)
    have := hsD_nonneg ij.2 (pdT I u) x
    calc (j.choose ij.1 : ℝ) * hsD ij.1 (fun y ↦ ((χ y : ℂ)) ^ s) x * hsD ij.2 (pdT I u) x
        ≤ (j.choose ij.1 : ℝ) * (K * (s : ℝ) ^ ij.1 * χ x ^ (s - ij.1)) *
            hsD ij.2 (pdT I u) x := by gcongr
      _ = c ij * hsD ij.2 (pdT I u) x := by simp only [hc]; ring
  calc Real.sqrt (∑ I : Fin k → Fin n, hsD j (fun y ↦ ((χ y : ℂ)) ^ s * pdT I u y) x ^ 2)
      ≤ Real.sqrt (∑ I : Fin k → Fin n,
          (∑ ij ∈ antidiagonal j, c ij * hsD ij.2 (pdT I u) x) ^ 2) :=
        sqrt_sum_sq_mono fun I ↦ ⟨hsD_nonneg _ _ _, hI I⟩
    _ ≤ ∑ ij ∈ antidiagonal j,
          Real.sqrt (∑ I : Fin k → Fin n, (c ij * hsD ij.2 (pdT I u) x) ^ 2) :=
        sqrt_sum_sq_sum_le _ _
    _ = ∑ ij ∈ antidiagonal j, c ij * hsD (ij.2 + k) u x :=
        Finset.sum_congr rfl fun ij _ ↦ sqrt_sum_const_mul_hsD_pdT hu (hc0 ij) _ _ x
    _ ≤ _ := by
        refine Finset.sum_le_sum fun ij hij ↦ ?_
        have h1 : ij.1 + ij.2 = j := mem_antidiagonal.1 hij
        have hpow : χ x ^ (s - ij.1) ≤ χ x ^ (ij.2 + k) :=
          pow_le_pow_of_le_one hχ0 (h01 x).2 (by omega)
        have := hsD_nonneg (ij.2 + k) u x
        calc c ij * hsD (ij.2 + k) u x
            = (j.choose ij.1 : ℝ) * (K * (s : ℝ) ^ ij.1) * (χ x ^ (s - ij.1) * hsD (ij.2 + k) u x) := by
              simp only [hc]; ring
          _ ≤ _ := by gcongr
end GroundTheory.Automorphic.Sobolev
