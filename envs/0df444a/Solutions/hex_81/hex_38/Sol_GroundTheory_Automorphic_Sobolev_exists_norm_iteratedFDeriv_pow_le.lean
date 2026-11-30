-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.exists_norm_iteratedFDeriv_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:41:47.390652+00:00
-- url     : https://prove2.me/submissions/6875b4aa-8e8d-40d5-9024-aaf2d71b571e

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_77.hex_88.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCutoff
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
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
open MeasureTheory
open scoped ContDiff Nat
noncomputable section
variable {n : ℕ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {χ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (h01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (L : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s i : ℕ) (x : EuclideanSpace ℝ (Fin n)), i ≤ L → i ≤ s →
      ‖iteratedFDeriv ℝ i (fun y ↦ ((χ y : ℂ)) ^ s) x‖ ≤ K * (s : ℝ) ^ i * χ x ^ (s - i) := by
  have hb : ∀ j : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ j χ x‖ ≤ C := fun j ↦
    (hχ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hχc.iteratedFDeriv j)
  choose C hC using hb
  set D : ℝ := 1 + ∑ j ∈ Finset.range (L + 1), |C j| with hD
  have hD1 : 1 ≤ D := by
    rw [hD]; linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range (L + 1)) ↦ abs_nonneg (C j)]
  have hDj : ∀ j ≤ L, ∀ x, ‖iteratedFDeriv ℝ j χ x‖ ≤ D := by
    intro j hj x
    calc ‖iteratedFDeriv ℝ j χ x‖ ≤ C j := hC j x
      _ ≤ |C j| := le_abs_self _
      _ ≤ ∑ j ∈ Finset.range (L + 1), |C j| :=
          Finset.single_le_sum (f := fun j ↦ |C j|) (fun j _ ↦ abs_nonneg _)
            (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
      _ ≤ D := by rw [hD]; linarith
  refine ⟨(L ! : ℝ) * D ^ L, by positivity, fun s i x hiL his ↦ ?_⟩
  have hfun : (fun y ↦ ((χ y : ℂ)) ^ s) =
      Complex.ofRealLI ∘ ((fun t : ℝ ↦ t ^ s) ∘ χ) := by
    funext y; simp
  have hcomp : ContDiff ℝ ∞ ((fun t : ℝ ↦ t ^ s) ∘ χ) := (contDiff_id.pow s).comp hχ
  rw [hfun, LinearIsometry.norm_iteratedFDeriv_comp_left _ hcomp.contDiffAt
    (by exact_mod_cast le_top)]
  obtain ⟨h0, h1⟩ := h01 x
  have key := norm_iteratedFDeriv_comp_le (g := fun t : ℝ ↦ t ^ s) (f := χ) (n := i)
    (contDiff_id.pow s) hχ (by exact_mod_cast le_top) x
    (C := (s : ℝ) ^ i * χ x ^ (s - i)) (D := D) (fun j hj ↦ ?_) (fun j hj1 hj ↦ ?_)
  · calc ‖iteratedFDeriv ℝ i ((fun t : ℝ ↦ t ^ s) ∘ χ) x‖
        ≤ i ! * ((s : ℝ) ^ i * χ x ^ (s - i)) * D ^ i := key
      _ ≤ L ! * ((s : ℝ) ^ i * χ x ^ (s - i)) * D ^ L := by
          have h1' : (i ! : ℝ) ≤ L ! := by exact_mod_cast Nat.factorial_le hiL
          have h2' : D ^ i ≤ D ^ L := pow_le_pow_right₀ hD1 hiL
          gcongr
      _ = (L ! : ℝ) * D ^ L * (s : ℝ) ^ i * χ x ^ (s - i) := by ring
  · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_pow, norm_mul, norm_pow,
      Real.norm_of_nonneg h0, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hjs : j ≤ s := hj.trans his
    have hsj : (s : ℝ) ^ j ≤ (s : ℝ) ^ i := by
      rcases Nat.eq_zero_or_pos s with hs | hs
      · have hi0 : i = 0 := by omega
        have hj0 : j = 0 := by omega
        rw [hi0, hj0]
      · exact pow_le_pow_right₀ (Nat.one_le_cast.mpr hs) hj
    calc (s.descFactorial j : ℝ) * χ x ^ (s - j) ≤ (s : ℝ) ^ j * χ x ^ (s - i) :=
          mul_le_mul (by exact_mod_cast Nat.descFactorial_le_pow s j)
            (pow_le_pow_of_le_one h0 h1 (by omega)) (by positivity) (by positivity)
      _ ≤ (s : ℝ) ^ i * χ x ^ (s - i) := mul_le_mul_of_nonneg_right hsj (by positivity)
  · exact (hDj j (hj.trans hiL) x).trans (le_self_pow₀ hD1 (by omega))
end GroundTheory.Automorphic.Sobolev
