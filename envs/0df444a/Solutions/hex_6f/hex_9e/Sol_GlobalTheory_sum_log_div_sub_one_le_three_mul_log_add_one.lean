-- Prove2me | solution 1 for GlobalTheory.sum_log_div_sub_one_le_three_mul_log_add_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:13:20.583466+00:00
-- url     : https://prove2.me/submissions/995813eb-17fc-41c8-ad2a-70ecabf095d1

import Mathlib
import Definitions.hex_dc.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivSubOneLeThreeMulLogAddOne
import Theorems.hex_e2.hex_44.Thm_GlobalTheory_sum_log_div_sub_one_le_two_mul_log
import Theorems.hex_16.hex_ea.Thm_GlobalTheory_log_div_sub_one_le_of_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (B : ℕ) (S : Finset ℕ), 3 ≤ B → (∀ p ∈ S, p.Prime) →
      (S.filter (fun p => B < p)).card ≤ B →
      ∑ p ∈ S, Real.log p / ((p : ℝ) - 1) ≤ 3 * Real.log B + 1 := by
  intro B S hB hS hc
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => B < p)]
  have h1 := sum_log_div_sub_one_le_two_mul_log (B := B) (by omega)
    (S.filter (fun p => ¬ B < p)) (fun p hp => by
      rw [Finset.mem_filter] at hp
      exact ⟨hS p hp.1, by omega⟩)
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hl : 0 ≤ Real.log B := Real.log_natCast_nonneg _
  have h2 : ∑ p ∈ S.filter (fun p => B < p), Real.log p / ((p : ℝ) - 1)
      ≤ (S.filter (fun p => B < p)).card • ((Real.log B + 1) / B) :=
    Finset.sum_le_card_nsmul _ _ _ fun p hp =>
      log_div_sub_one_le_of_lt (by omega) (Finset.mem_filter.1 hp).2
  rw [nsmul_eq_mul] at h2
  have h3 : ((S.filter (fun p => B < p)).card : ℝ) * ((Real.log B + 1) / B)
      ≤ B * ((Real.log B + 1) / B) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  rw [mul_div_cancel₀ _ hB0.ne'] at h3
  linarith
end GlobalTheory
