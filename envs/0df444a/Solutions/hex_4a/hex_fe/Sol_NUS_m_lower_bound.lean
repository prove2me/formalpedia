-- Prove2me | solution 1 for NUS.m_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T07:12:26.702111+00:00
-- url     : https://prove2.me/submissions/8b457322-ce36-4baf-b6f1-e9387145a8fc

import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
import Definitions.hex_fd.hex_26.Def_NUSLean_Main
import Theorems.hex_06.hex_14.Thm_NUS_main_lower_bound
import Theorems.hex_f5.hex_74.Thm_NUS_m_spec


set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
theorem _root_.solution :
    ∃ c : ℝ, 0 < c ∧ ∃ p₀ : ℕ, ∀ p : ℕ, Fact p.Prime → p₀ ≤ p →
      c * (Real.log p / Real.log (Real.log p)) ^ 2 ≤ m p := by
  obtain ⟨c, hc, p₀, hmain⟩ := main_lower_bound
  refine ⟨c, hc, max p₀ 3, ?_⟩
  intro p hp hp₀
  haveI := hp
  have hp2 : p ≠ 2 := by
    have h3 := le_trans (le_max_right p₀ 3) hp₀
    omega
  obtain ⟨A, hAcard, hm2, hAnus⟩ := m_spec p hp2
  have h2A : 2 ≤ A.card := by rw [hAcard]; exact hm2
  have := hmain p hp (le_trans (le_max_left p₀ 3) hp₀) A h2A hAnus
  rw [hAcard] at this
  exact this
end NUS
