-- Prove2me | solution 1 for GlobalTheory.K5.QRoot.dL_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:43:36.63465+00:00
-- url     : https://prove2.me/submissions/dab4c145-890b-40f8-b71f-9a4eb119cd85

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReparametrizationByTowerParameter
import Theorems.hex_8c.hex_70.Thm_GlobalTheory_K5_QRoot_vL_coeff
import Theorems.hex_80.hex_fe.Thm_GlobalTheory_K5_QRoot_vL_coeff_of_not_dvd
import Theorems.hex_4a.hex_17.Thm_GlobalTheory_K5_QRoot_coeff_mul_qj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.QRoot
variable (p : ℕ) [hp : Fact p.Prime] (n : ℕ)
namespace GlobalTheory.K5.QRoot
theorem _root_.solution (b : ℕ → Lau p) (j : ℕ) (hj : j < p ^ n) :
    dL p n j (∑ k ∈ Finset.range (p ^ n), vL p n (b k) * HahnSeries.single (k : ℤ) (1 : ℤ_[p])) = b j := by
  ext i
  rw [dL_coeff, HahnSeries.coeff_sum]
  simp only [coeff_mul_qj]
  have hN := pn_pos p n
  rw [Finset.sum_eq_single j]
  · rw [show (p : ℤ) ^ n * i + (j : ℤ) - (j : ℤ) = (p : ℤ) ^ n * i by ring, vL_coeff]
  · intro k hk hne
    apply vL_coeff_of_not_dvd
    rintro ⟨m, hm⟩
    apply hne
    have hkN : (k : ℤ) < (p : ℤ) ^ n := by exact_mod_cast (Finset.mem_range.1 hk)
    have hjN : (j : ℤ) < (p : ℤ) ^ n := by exact_mod_cast hj
    have h1 : ((j : ℤ) - k) = (p : ℤ) ^ n * (m - i) := by linarith
    have h2 : m - i = 0 := by
      by_contra h0
      rcases lt_or_gt_of_ne h0 with h0 | h0
      · have : (p : ℤ) ^ n * (m - i) ≤ -(p : ℤ) ^ n := by nlinarith
        omega
      · have : (p : ℤ) ^ n ≤ (p : ℤ) ^ n * (m - i) := by nlinarith
        omega
    rw [h2, mul_zero] at h1
    omega
  · intro h; exact absurd (Finset.mem_range.2 hj) h
end GlobalTheory.K5.QRoot
