-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.hsD_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:50:25.077307+00:00
-- url     : https://prove2.me/submissions/1ca46418-c317-423e-ab22-a298f7acb980

import Mathlib
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Definitions.hex_77.hex_88.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCutoff
import Definitions.hex_b2.hex_0d.Def_GroundTheory_AutomorphicForms_PartialDifferential_SqrtSumPdTMulSubLe
import Theorems.hex_c9.hex_50.Thm_GroundTheory_Automorphic_Sobolev_pd_mul
import Theorems.hex_57.hex_27.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_zero
import Theorems.hex_92.hex_a3.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_zero
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_fa.hex_b6.Thm_GroundTheory_Automorphic_Sobolev_contDiff_pd
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_06.hex_a5.Thm_GroundTheory_Automorphic_Sobolev_hsD_add_le
import Theorems.hex_9f.hex_5c.Thm_GroundTheory_Automorphic_Sobolev_hsD_nonneg
import Theorems.hex_db.hex_56.Thm_GroundTheory_Automorphic_Sobolev_hsD_succ_sq
import Theorems.hex_62.hex_06.Thm_GroundTheory_Automorphic_Sobolev_hsD_zero
import Theorems.hex_0c.hex_05.Thm_GroundTheory_Automorphic_Sobolev_sqrt_sum_sq_add_le
import Theorems.hex_48.hex_28.Thm_GroundTheory_Automorphic_Sobolev_sqrt_sum_sq_const_mul
import Theorems.hex_3c.hex_02.Thm_GroundTheory_Automorphic_Sobolev_sqrt_sum_sq_le_sum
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
open scoped ContDiff
open Finset
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution (k : ℕ) : ∀ {f g : 𝔼 → ℂ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ∀ x : 𝔼,
    hsD k (fun y ↦ f y * g y) x ≤
      ∑ ij ∈ antidiagonal k, (k.choose ij.1 : ℝ) * hsD ij.1 f x * hsD ij.2 g x := by
  induction k with
  | zero =>
    intro f g hf hg x
    simp [hsD_zero]
  | succ k ih =>
    intro f g hf hg x
    have hfg : ContDiff ℝ ∞ (fun y ↦ f y * g y) := hf.mul hg
    set S : ℕ × ℕ → Fin n → ℝ := fun ij i ↦ (k.choose ij.1 : ℝ) *
      (hsD ij.2 g x * hsD ij.1 (pd i f) x + hsD ij.1 f x * hsD ij.2 (pd i g) x) with hS
    have hi : ∀ i, |hsD k (pd i (fun y ↦ f y * g y)) x| ≤
        ∑ ij ∈ antidiagonal k, 1 * S ij i := by
      intro i
      rw [abs_of_nonneg (hsD_nonneg _ _ _), pd_mul hf hg i]
      calc hsD k (fun y ↦ pd i f y * g y + f y * pd i g y) x
          ≤ hsD k (fun y ↦ pd i f y * g y) x + hsD k (fun y ↦ f y * pd i g y) x :=
            hsD_add_le ((contDiff_pd hf i).mul hg) (hf.mul (contDiff_pd hg i)) k x
        _ ≤ (∑ ij ∈ antidiagonal k, (k.choose ij.1 : ℝ) * hsD ij.1 (pd i f) x * hsD ij.2 g x) +
            ∑ ij ∈ antidiagonal k, (k.choose ij.1 : ℝ) * hsD ij.1 f x * hsD ij.2 (pd i g) x :=
            add_le_add (ih (contDiff_pd hf i) hg x) (ih hf (contDiff_pd hg i) x)
        _ = ∑ ij ∈ antidiagonal k, 1 * S ij i := by
            rw [← sum_add_distrib]
            refine sum_congr rfl fun ij _ ↦ ?_
            simp only [hS]
            ring
    have hsucc : ∀ h : 𝔼 → ℂ, ContDiff ℝ ∞ h → ∀ j,
        Real.sqrt (∑ i, hsD j (pd i h) x ^ 2) = hsD (j + 1) h x :=
      fun h hh j ↦ by rw [← hsD_succ_sq hh, Real.sqrt_sq (hsD_nonneg _ _ _)]
    rw [← hsucc _ hfg k]
    calc Real.sqrt (∑ i, hsD k (pd i (fun y ↦ f y * g y)) x ^ 2)
        ≤ ∑ ij ∈ antidiagonal k, 1 * Real.sqrt (∑ i, S ij i ^ 2) :=
          sqrt_sum_sq_le_sum _ _ _ _ (fun _ _ ↦ zero_le_one) hi
      _ ≤ ∑ ij ∈ antidiagonal k, (k.choose ij.1 : ℝ) *
            (hsD ij.2 g x * hsD (ij.1 + 1) f x + hsD ij.1 f x * hsD (ij.2 + 1) g x) := by
          refine sum_le_sum fun ij _ ↦ ?_
          rw [one_mul]
          simp only [hS]
          rw [sqrt_sum_sq_const_mul, abs_of_nonneg (by positivity)]
          gcongr
          calc Real.sqrt (∑ i, (hsD ij.2 g x * hsD ij.1 (pd i f) x +
                hsD ij.1 f x * hsD ij.2 (pd i g) x) ^ 2)
              ≤ Real.sqrt (∑ i, (hsD ij.2 g x * hsD ij.1 (pd i f) x) ^ 2) +
                Real.sqrt (∑ i, (hsD ij.1 f x * hsD ij.2 (pd i g) x) ^ 2) :=
                sqrt_sum_sq_add_le _ _
            _ = hsD ij.2 g x * hsD (ij.1 + 1) f x + hsD ij.1 f x * hsD (ij.2 + 1) g x := by
                rw [sqrt_sum_sq_const_mul, sqrt_sum_sq_const_mul, hsucc f hf, hsucc g hg,
                  abs_of_nonneg (hsD_nonneg _ _ _), abs_of_nonneg (hsD_nonneg _ _ _)]
      _ = ∑ ij ∈ antidiagonal (k + 1), ((k + 1).choose ij.1 : ℝ) * hsD ij.1 f x * hsD ij.2 g x := by
          have e := sum_antidiagonal_choose_succ_mul (R := ℝ) (fun i j ↦ hsD i f x * hsD j g x) k
          simp_rw [mul_assoc]
          rw [e]
          have e2 : ∀ ij ∈ antidiagonal k, (k.choose ij.2 : ℝ) = (k.choose ij.1 : ℝ) := by
            intro ij hij
            rw [HasAntidiagonal.mem_antidiagonal] at hij
            rw [← hij, Nat.choose_symm_add]
          have e3 : ∑ ij ∈ antidiagonal k, (k.choose ij.2 : ℝ) * (hsD (ij.1 + 1) f x * hsD ij.2 g x) =
              ∑ ij ∈ antidiagonal k, (k.choose ij.1 : ℝ) * (hsD (ij.1 + 1) f x * hsD ij.2 g x) :=
            sum_congr rfl fun ij hij ↦ by rw [e2 ij hij]
          rw [e3, ← sum_add_distrib]
          refine sum_congr rfl fun ij _ ↦ ?_
          ring
end GroundTheory.Automorphic.Sobolev
