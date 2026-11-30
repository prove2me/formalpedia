-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.sqrt_sum_diffOp_weight_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T22:37:57.943302+00:00
-- url     : https://prove2.me/submissions/2c31d8e4-e59e-44e4-9d1f-67764a3ae382

import Mathlib
import Definitions.hex_b2.hex_0d.Def_GroundTheory_AutomorphicForms_PartialDifferential_SqrtSumPdTMulSubLe
import Definitions.hex_42.hex_24.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoStep
import Theorems.hex_f5.hex_84.Thm_GroundTheory_Automorphic_Sobolev_contDiff_weight
import Theorems.hex_5c.hex_60.Thm_GroundTheory_Automorphic_Sobolev_norm_cutoff_pow
import Theorems.hex_de.hex_3d.Thm_GroundTheory_Automorphic_Sobolev_sqrt_sum_const_mul_hsD_pdT
import Theorems.hex_5e.hex_dd.Thm_GroundTheory_Automorphic_Sobolev_sqrt_sum_diffOp_pdT_le
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_71.hex_35.Thm_GroundTheory_Automorphic_Sobolev_contDiff_pdT
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_9f.hex_5c.Thm_GroundTheory_Automorphic_Sobolev_hsD_nonneg
import Theorems.hex_1f.hex_03.Thm_GroundTheory_Automorphic_Sobolev_norm_pderiv_mul_sub_le
import Theorems.hex_0c.hex_05.Thm_GroundTheory_Automorphic_Sobolev_sqrt_sum_sq_add_le
import Theorems.hex_48.hex_28.Thm_GroundTheory_Automorphic_Sobolev_sqrt_sum_sq_const_mul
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
theorem _root_.solution {A : Finset (Fin n → ℕ)}
    {a : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ} (ha : ∀ α ∈ A, ContDiff ℝ ∞ (a α))
    {A₀ : ℝ} (hA₀0 : 0 ≤ A₀) (hA₀ : ∀ α ∈ A, ∀ x, ‖a α x‖ ≤ A₀) {m : ℕ}
    (hA : ∀ α ∈ A, mabs α ≤ m)
    {u : EuclideanSpace ℝ (Fin n) → ℂ} (hu : ContDiff ℝ ∞ u)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hPu : ∀ x ∈ U, diffOp A a u x = 0)
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : ContDiff ℝ ∞ χ) (h01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχU : ∀ x, x ∉ U → χ x = 0)
    {Ca Ma : ℝ} (hCa : 0 ≤ Ca) (hMa : 0 ≤ Ma)
    (hcoef : ∀ α ∈ A, ∀ x ∈ U, ∀ i, hsD i (a α) x ≤ Ca * Ma ^ i * i.factorial)
    {K : ℝ} (hK0 : 0 ≤ K) {L₀ : ℕ}
    (hK : ∀ (s i : ℕ) (x : EuclideanSpace ℝ (Fin n)), i ≤ L₀ → i ≤ s →
      hsD i (fun y ↦ ((χ y : ℂ)) ^ s) x ≤ K * (s : ℝ) ^ i * χ x ^ (s - i))
    (hmL : m ≤ L₀) {k s : ℕ} (hs : s = k + m) (hs1 : 1 ≤ s) (x : EuclideanSpace ℝ (Fin n)) :
    Real.sqrt (∑ I : Fin k → Fin n,
        ‖diffOp A a (fun y ↦ ((χ y : ℂ)) ^ s * pdT I u y) x‖ ^ 2) ≤
      ∑ α ∈ A, ∑ ij ∈ (antidiagonal k).filter (fun ij ↦ 0 < ij.1),
          (k.choose ij.1 : ℝ) * (Ca * Ma ^ ij.1 * ij.1.factorial) *
            (χ x ^ (mabs α + ij.2) * hsD (mabs α + ij.2) u x) +
        ∑ α ∈ A, A₀ * ∑ ij ∈ (antidiagonal (mabs α)).filter (fun ij ↦ 0 < ij.1),
          ((mabs α).choose ij.1 : ℝ) * (K * (s : ℝ) ^ ij.1) *
            (χ x ^ (ij.2 + k) * hsD (ij.2 + k) u x) := by
  have hw := contDiff_weight hχ s
  have hχ0 := (h01 x).1
  have hdec : ∀ I : Fin k → Fin n, diffOp A a (fun y ↦ ((χ y : ℂ)) ^ s * pdT I u y) x =
      ((χ x : ℂ)) ^ s * diffOp A a (pdT I u) x + ∑ α ∈ A, a α x *
        (pderiv α (fun y ↦ ((χ y : ℂ)) ^ s * pdT I u y) x -
          ((χ x : ℂ)) ^ s * pderiv α (pdT I u) x) := by
    intro I
    simp only [diffOp]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  set c : ℕ → ℕ × ℕ → ℝ := fun q ij ↦ (q.choose ij.1 : ℝ) * (K * (s : ℝ) ^ ij.1) *
    χ x ^ (s - ij.1) with hc
  have hc0 : ∀ q ij, 0 ≤ c q ij := fun q ij ↦ by simp only [hc]; positivity
  set F : ℕ → Finset (ℕ × ℕ) := fun q ↦ (antidiagonal q).filter (fun ij ↦ 0 < ij.1) with hF
  have hcomm : ∀ (I : Fin k → Fin n), ∀ α ∈ A,
      ‖pderiv α (fun y ↦ ((χ y : ℂ)) ^ s * pdT I u y) x -
        ((χ x : ℂ)) ^ s * pderiv α (pdT I u) x‖ ≤
      ∑ ij ∈ F (mabs α), c (mabs α) ij * hsD ij.2 (pdT I u) x := by
    intro I α hα
    refine (norm_pderiv_mul_sub_le hw (contDiff_pdT hu I) α x).trans
      (Finset.sum_le_sum fun ij hij ↦ ?_)
    have h1 : ij.1 + ij.2 = mabs α := mem_antidiagonal.1 (Finset.mem_filter.1 hij).1
    have hαm := hA α hα
    have hb := hK s ij.1 x (by omega) (by omega)
    have := hsD_nonneg ij.2 (pdT I u) x
    calc ((mabs α).choose ij.1 : ℝ) * hsD ij.1 (fun y ↦ ((χ y : ℂ)) ^ s) x *
          hsD ij.2 (pdT I u) x
        ≤ ((mabs α).choose ij.1 : ℝ) * (K * (s : ℝ) ^ ij.1 * χ x ^ (s - ij.1)) *
            hsD ij.2 (pdT I u) x := by gcongr
      _ = c (mabs α) ij * hsD ij.2 (pdT I u) x := by simp only [hc]; ring
  have hI : ∀ I : Fin k → Fin n,
      ‖diffOp A a (fun y ↦ ((χ y : ℂ)) ^ s * pdT I u y) x‖ ≤
        χ x ^ s * ‖diffOp A a (pdT I u) x‖ +
          ∑ α ∈ A, A₀ * ∑ ij ∈ F (mabs α), c (mabs α) ij * hsD ij.2 (pdT I u) x := by
    intro I
    rw [hdec I]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_cutoff_pow h01]
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α hα ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul (hA₀ α hα x) (hcomm I α hα) (norm_nonneg _) hA₀0
  have hsplit : Real.sqrt (∑ I : Fin k → Fin n,
        ‖diffOp A a (fun y ↦ ((χ y : ℂ)) ^ s * pdT I u y) x‖ ^ 2) ≤
      χ x ^ s * Real.sqrt (∑ I : Fin k → Fin n, ‖diffOp A a (pdT I u) x‖ ^ 2) +
        ∑ α ∈ A, A₀ * ∑ ij ∈ F (mabs α), c (mabs α) ij * hsD (ij.2 + k) u x := by
    calc Real.sqrt (∑ I : Fin k → Fin n,
          ‖diffOp A a (fun y ↦ ((χ y : ℂ)) ^ s * pdT I u y) x‖ ^ 2)
        ≤ Real.sqrt (∑ I : Fin k → Fin n, (χ x ^ s * ‖diffOp A a (pdT I u) x‖ +
            ∑ α ∈ A, A₀ * ∑ ij ∈ F (mabs α), c (mabs α) ij * hsD ij.2 (pdT I u) x) ^ 2) :=
          sqrt_sum_sq_mono fun I ↦ ⟨norm_nonneg _, hI I⟩
      _ ≤ Real.sqrt (∑ I : Fin k → Fin n, (χ x ^ s * ‖diffOp A a (pdT I u) x‖) ^ 2) +
            Real.sqrt (∑ I : Fin k → Fin n, (∑ α ∈ A, A₀ * ∑ ij ∈ F (mabs α),
              c (mabs α) ij * hsD ij.2 (pdT I u) x) ^ 2) := sqrt_sum_sq_add_le _ _
      _ ≤ χ x ^ s * Real.sqrt (∑ I : Fin k → Fin n, ‖diffOp A a (pdT I u) x‖ ^ 2) +
            ∑ α ∈ A, A₀ * ∑ ij ∈ F (mabs α), c (mabs α) ij * hsD (ij.2 + k) u x := by
          refine add_le_add (le_of_eq ?_) ?_
          · rw [sqrt_sum_sq_const_mul, abs_of_nonneg (by positivity)]
          · refine (sqrt_sum_sq_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
            rw [sqrt_sum_sq_const_mul, abs_of_nonneg hA₀0]
            gcongr
            refine (sqrt_sum_sq_sum_le _ _).trans (le_of_eq ?_)
            exact Finset.sum_congr rfl fun ij _ ↦ sqrt_sum_const_mul_hsD_pdT hu (hc0 _ ij) _ _ x
  refine hsplit.trans (add_le_add ?_ ?_)
  · by_cases hx : x ∈ U
    · have h := sqrt_sum_diffOp_pdT_le ha hu hU hPu hCa hMa hcoef k hx
      calc χ x ^ s * Real.sqrt (∑ I : Fin k → Fin n, ‖diffOp A a (pdT I u) x‖ ^ 2)
          ≤ χ x ^ s * ∑ α ∈ A, ∑ ij ∈ (antidiagonal k).filter (fun ij ↦ 0 < ij.1),
              (k.choose ij.1 : ℝ) * (Ca * Ma ^ ij.1 * ij.1.factorial) *
                hsD (mabs α + ij.2) u x := by gcongr
        _ = ∑ α ∈ A, ∑ ij ∈ (antidiagonal k).filter (fun ij ↦ 0 < ij.1),
              (k.choose ij.1 : ℝ) * (Ca * Ma ^ ij.1 * ij.1.factorial) *
                (χ x ^ s * hsD (mabs α + ij.2) u x) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun ij _ ↦ by ring
        _ ≤ _ := by
            refine Finset.sum_le_sum fun α hα ↦ Finset.sum_le_sum fun ij hij ↦ ?_
            have h1 : ij.1 + ij.2 = k := mem_antidiagonal.1 (Finset.mem_filter.1 hij).1
            have hαm := hA α hα
            have hpow : χ x ^ s ≤ χ x ^ (mabs α + ij.2) :=
              pow_le_pow_of_le_one hχ0 (h01 x).2 (by omega)
            have := hsD_nonneg (mabs α + ij.2) u x
            gcongr
    · have h0 : χ x = 0 := hχU x hx
      rw [h0, zero_pow (by omega), zero_mul]
      refine Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun ij _ ↦ ?_
      have := hsD_nonneg (mabs α + ij.2) u x
      positivity
  · refine Finset.sum_le_sum fun α hα ↦
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ij hij ↦ ?_) hA₀0
    have h1 : ij.1 + ij.2 = mabs α := mem_antidiagonal.1 (Finset.mem_filter.1 hij).1
    have hαm := hA α hα
    have hpow : χ x ^ (s - ij.1) ≤ χ x ^ (ij.2 + k) :=
      pow_le_pow_of_le_one hχ0 (h01 x).2 (by omega)
    have := hsD_nonneg (ij.2 + k) u x
    calc c (mabs α) ij * hsD (ij.2 + k) u x
        = ((mabs α).choose ij.1 : ℝ) * (K * (s : ℝ) ^ ij.1) *
            (χ x ^ (s - ij.1) * hsD (ij.2 + k) u x) := by simp only [hc]; ring
      _ ≤ _ := by gcongr
end GroundTheory.Automorphic.Sobolev
