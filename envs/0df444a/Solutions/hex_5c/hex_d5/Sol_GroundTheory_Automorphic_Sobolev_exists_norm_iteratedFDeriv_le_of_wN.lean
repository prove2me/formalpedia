-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.exists_norm_iteratedFDeriv_le_of_wN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:22:02.800991+00:00
-- url     : https://prove2.me/submissions/bc066fe2-6eaa-44c3-b535-cbac9af5b319

import Mathlib
import Definitions.hex_1e.hex_cb.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoSeries
import Definitions.hex_42.hex_24.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoStep
import Definitions.hex_ca.hex_87.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoGarding
import Definitions.hex_97.hex_39.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoelliptic
import Theorems.hex_9d.hex_c7.Thm_GroundTheory_Automorphic_Sobolev_powMul_self_le
import Theorems.hex_6c.hex_44.Thm_GroundTheory_Automorphic_Sobolev_pow_self_le_exp_mul_factorial
import Theorems.hex_f2.hex_64.Thm_GroundTheory_Automorphic_Sobolev_factorial_add_le
import Theorems.hex_73.hex_9d.Thm_GroundTheory_Automorphic_Sobolev_hsD_le_of_sobolev
import Theorems.hex_9d.hex_b4.Thm_GroundTheory_Automorphic_Sobolev_norm_iteratedFDeriv_le_hsD
import Theorems.hex_20.hex_0a.Thm_GroundTheory_Automorphic_Sobolev_sum_antidiagonal_choose_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory Finset
open scoped ContDiff
noncomputable section
variable {n : ℕ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {u : EuclideanSpace ℝ (Fin n) → ℂ}
    (hu : ContDiff ℝ ∞ u) (hu_c : HasCompactSupport u) {χ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (h01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) {K : ℝ} (hK0 : 0 ≤ K) {L₀ : ℕ}
    (hK : ∀ (s i : ℕ) (x : EuclideanSpace ℝ (Fin n)), i ≤ L₀ → i ≤ s →
      hsD i (fun y ↦ ((χ y : ℂ)) ^ s) x ≤ K * (s : ℝ) ^ i * χ x ^ (s - i))
    {σ : ℕ} (hσL : σ ≤ L₀) {CS : ℝ} (hCS : 0 ≤ CS)
    (hsob : ∀ w : EuclideanSpace ℝ (Fin n) → ℂ, ContDiff ℝ ∞ w → HasCompactSupport w →
      ∀ x, ‖w x‖ ≤ CS * (l2n (hsD 0 w) + l2n (hsD σ w)))
    {B L : ℝ} (hB : 0 ≤ B) (hL : 1 ≤ L) (hN : ∀ p : ℕ, wN χ u p ≤ B * L ^ p * (p : ℝ) ^ p) :
    ∃ C M : ℝ, ∀ (k : ℕ) (y : EuclideanSpace ℝ (Fin n)), χ y = 1 →
      ‖iteratedFDeriv ℝ k u y‖ ≤ C * M ^ k * k.factorial := by
  set e := Real.exp 1
  have he : 0 ≤ e := (Real.exp_pos 1).le
  refine ⟨CS * (2 * 2 ^ σ * K * B) * (σ.factorial * (2 * e * L) ^ σ), 2 * e * L, fun k y hy ↦ ?_⟩
  set s := k + σ with hs
  have hL0 : 0 ≤ L := by linarith

  have hterm : ∀ j, j ≤ σ → ∑ ij ∈ antidiagonal j, (j.choose ij.1 : ℝ) *
      (K * ((k + σ : ℕ) : ℝ) ^ ij.1) * wN χ u (ij.2 + k) ≤ 2 ^ σ * K * (B * L ^ s * (s : ℝ) ^ s) := by
    intro j hj
    calc ∑ ij ∈ antidiagonal j, (j.choose ij.1 : ℝ) * (K * ((k + σ : ℕ) : ℝ) ^ ij.1) *
          wN χ u (ij.2 + k)
        ≤ ∑ ij ∈ antidiagonal j, (j.choose ij.1 : ℝ) * K * (B * L ^ s * (s : ℝ) ^ s) := by
          refine Finset.sum_le_sum fun ij hij ↦ ?_
          have h1 : ij.1 + ij.2 = j := mem_antidiagonal.1 hij
          have hb := hN (ij.2 + k)
          have hp := powMul_self_le (s := s) (i := ij.1) (q := ij.2 + k) (by omega)
          have hLq : L ^ (ij.2 + k) ≤ L ^ s := pow_le_pow_right₀ hL (by omega)
          have hsi : (0 : ℝ) ≤ (s : ℝ) ^ ij.1 := by positivity
          have hqq : (0 : ℝ) ≤ ((ij.2 + k : ℕ) : ℝ) ^ (ij.2 + k) := by positivity
          calc (j.choose ij.1 : ℝ) * (K * ((k + σ : ℕ) : ℝ) ^ ij.1) * wN χ u (ij.2 + k)
              ≤ (j.choose ij.1 : ℝ) * (K * (s : ℝ) ^ ij.1) *
                  (B * L ^ (ij.2 + k) * ((ij.2 + k : ℕ) : ℝ) ^ (ij.2 + k)) := by
                gcongr
            _ = (j.choose ij.1 : ℝ) * K * B * (L ^ (ij.2 + k) *
                  ((s : ℝ) ^ ij.1 * ((ij.2 + k : ℕ) : ℝ) ^ (ij.2 + k))) := by ring
            _ ≤ (j.choose ij.1 : ℝ) * K * B * (L ^ s * (s : ℝ) ^ s) := by gcongr
            _ = _ := by ring
      _ = (∑ ij ∈ antidiagonal j, (j.choose ij.1 : ℝ)) * K * (B * L ^ s * (s : ℝ) ^ s) := by
          rw [Finset.sum_mul, Finset.sum_mul]
      _ ≤ 2 ^ σ * K * (B * L ^ s * (s : ℝ) ^ s) := by
          rw [sum_antidiagonal_choose_eq]
          have : (0 : ℝ) ≤ B * L ^ s * (s : ℝ) ^ s := by positivity
          gcongr
          · norm_num
  have hmain := hsD_le_of_sobolev hu hu_c hχ h01 hK0 hK hσL hCS hsob k hy
  have hss : (s : ℝ) ^ s ≤ e ^ s * (2 ^ s * k.factorial * σ.factorial) :=
    (pow_self_le_exp_mul_factorial s).trans (by gcongr; exact factorial_add_le k σ)
  calc ‖iteratedFDeriv ℝ k u y‖ ≤ hsD k u y := norm_iteratedFDeriv_le_hsD k u y
    _ ≤ CS * (2 ^ σ * K * (B * L ^ s * (s : ℝ) ^ s) + 2 ^ σ * K * (B * L ^ s * (s : ℝ) ^ s)) :=
        hmain.trans (mul_le_mul_of_nonneg_left (add_le_add (hterm 0 (Nat.zero_le _))
          (hterm σ le_rfl)) hCS)
    _ = CS * (2 * 2 ^ σ * K * B) * (L ^ s * (s : ℝ) ^ s) := by ring
    _ ≤ CS * (2 * 2 ^ σ * K * B) * (L ^ s * (e ^ s * (2 ^ s * k.factorial * σ.factorial))) := by
        have : 0 ≤ CS * (2 * 2 ^ σ * K * B) := by positivity
        gcongr
    _ = CS * (2 * 2 ^ σ * K * B) * (σ.factorial * (2 * e * L) ^ σ) * (2 * e * L) ^ k *
          k.factorial := by
        rw [hs]; ring
end GroundTheory.Automorphic.Sobolev
