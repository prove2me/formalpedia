-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.Sums.sum_log_div_sq_mod_pm_one_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T18:40:08.547253+00:00
-- url     : https://prove2.me/submissions/6dda9ad4-516c-4204-9ab3-2e835b1430ab

import Mathlib
import Definitions.hex_bb.hex_a0.Def_Development_AutomorphicArithmetic_ResidueCharacters_SumLogDivSqModPmOneLe
import Theorems.hex_53.hex_15.Thm_Formalism_MainNotions_TwistedPlaces_Sums_ap_sum
import Theorems.hex_d3.hex_48.Thm_Formalism_MainNotions_TwistedPlaces_Sums_logsq_anti
import Theorems.hex_a1.hex_13.Thm_Formalism_MainNotions_TwistedPlaces_Sums_logAddTwoDivSelf_le_of_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces Formalism.MainNotions.TwistedPlaces.Sums
open Real Finset
namespace Formalism.MainNotions.TwistedPlaces.Sums
theorem _root_.solution (T : Finset ℕ) (M : ℕ) (Y : ℝ) (hY : 3 ≤ Y) (hYM : Y ≤ (M : ℝ) - 1) :
    ∑ l ∈ T.filter (fun l : ℕ => 2 ≤ l ∧ (l % M = 1 ∨ l % M = M - 1)), Real.log l / (l : ℝ) ^ 2 ≤
      2 * Real.log Y / Y ^ 2 + 2 * (Real.log Y + 2) / (Y * M) := by
  classical
  have hM4 : (4 : ℝ) ≤ M := by linarith
  have hM4n : 4 ≤ M := by exact_mod_cast hM4
  have hMpos : (0 : ℝ) < M := by linarith
  set f : ℕ → ℝ := fun l => Real.log l / (l : ℝ) ^ 2 with hf
  have fnn : ∀ l, 0 ≤ f l := by
    intro l
    have := Real.log_natCast_nonneg l
    simp only [hf]
    positivity
  have hsplit : ∑ l ∈ T.filter (fun l : ℕ => 2 ≤ l ∧ (l % M = 1 ∨ l % M = M - 1)), f l ≤
      ∑ l ∈ T.filter (fun l : ℕ => 2 ≤ l ∧ l % M = 1), f l +
      ∑ l ∈ T.filter (fun l : ℕ => 2 ≤ l ∧ l % M = M - 1), f l := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro l _
    have := fnn l
    split_ifs <;> first | linarith | (exfalso; tauto)
  have h1 := ap_sum (T.filter (fun l : ℕ => 2 ≤ l ∧ l % M = 1)) (M + 1) M (by omega) (by omega) (by
    intro l hl
    simp only [Finset.mem_filter] at hl
    have h := Nat.div_add_mod l M
    rw [hl.2.2] at h
    obtain ⟨q, hq⟩ : ∃ q, l / M = q + 1 := by
      rcases Nat.eq_zero_or_pos (l / M) with h0 | h0
      · rw [h0] at h; omega
      · exact ⟨l / M - 1, by omega⟩
    rw [hq] at h
    exact ⟨q, by linarith⟩)
  have h2 := ap_sum (T.filter (fun l : ℕ => 2 ≤ l ∧ l % M = M - 1)) (M - 1) M (by omega) (by omega) (by
    intro l hl
    simp only [Finset.mem_filter] at hl
    have h := Nat.div_add_mod l M
    rw [hl.2.2] at h
    exact ⟨l / M, by linarith⟩)
  have c1 : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; ring
  have c2 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [c1] at h1
  rw [c2] at h2
  have a1 : Real.log ((M : ℝ) + 1) / ((M : ℝ) + 1) ^ 2 ≤ Real.log Y / Y ^ 2 := logsq_anti hY (by linarith)
  have a2 : Real.log ((M : ℝ) - 1) / ((M : ℝ) - 1) ^ 2 ≤ Real.log Y / Y ^ 2 := logsq_anti hY hYM
  have b1 : frobeniusStickelbergerDetMulSigmaCube ((M : ℝ) + 1) / M ≤ frobeniusStickelbergerDetMulSigmaCube Y / M :=
    div_le_div_of_nonneg_right (logAddTwoDivSelf_le_of_le (by linarith) (by linarith)) hMpos.le
  have b2 : frobeniusStickelbergerDetMulSigmaCube ((M : ℝ) - 1) / M ≤ frobeniusStickelbergerDetMulSigmaCube Y / M :=
    div_le_div_of_nonneg_right (logAddTwoDivSelf_le_of_le (by linarith) hYM) hMpos.le
  have e : frobeniusStickelbergerDetMulSigmaCube Y / M = (Real.log Y + 2) / (Y * M) := by unfold frobeniusStickelbergerDetMulSigmaCube; rw [div_div]
  have e2 : 2 * Real.log Y / Y ^ 2 + 2 * (Real.log Y + 2) / (Y * M) =
      2 * (Real.log Y / Y ^ 2) + 2 * ((Real.log Y + 2) / (Y * M)) := by ring
  simp only [hf] at hsplit
  linarith
end Formalism.MainNotions.TwistedPlaces.Sums
