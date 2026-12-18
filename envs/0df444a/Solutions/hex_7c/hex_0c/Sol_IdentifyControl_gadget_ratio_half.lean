-- Prove2me | solution 1 for IdentifyControl.gadget_ratio_half
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:43:12.179546+00:00
-- url     : https://prove2.me/submissions/1311eb77-6487-4290-84b8-2e5fb239a829

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_be.hex_b9.Def_IdentifyControl_SetCoverX
import Theorems.hex_d6.hex_95.Thm_IdentifyControl_gadget_approx
import Theorems.hex_21.hex_de.Thm_IdentifyControl_card_Xsc
import Theorems.hex_10.hex_ba.Thm_IdentifyControl_estimate_half

set_option autoImplicit false

open IdentifyControl SCX

theorem solution (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ (n r : ℕ) (fam : Fin r → Finset (Fin n)), (∀ u : Fin n, ∃ T, u ∈ fam T) → N ≤ n →
      ∀ S : Finset (Arc n r), IsIdentifying (Xsc fam) S →
      (∀ S' : Finset (Arc n r), IsIdentifying (Xsc fam) S' →
        (S.card : ℝ) ≤ c * Real.log (Xsc fam).ncard * S'.card) →
      ∀ C₀ : Finset (Fin r), (∀ u : Fin n, ∃ T ∈ C₀, u ∈ fam T) →
      ∃ C : Finset (Fin r), (∀ u : Fin n, ∃ T ∈ C, u ∈ fam T) ∧
        (C.card : ℝ) ≤ c * (2 + δ) * Real.log n * C₀.card := by
  obtain ⟨N, hN⟩ := estimate_half δ hδ
  refine ⟨max N 1, fun n r fam hcov hn S hS happrox C₀ hC₀ => ?_⟩
  obtain ⟨C, hC, hcard⟩ := gadget_approx fam hcov _ S hS happrox C₀ hC₀
  refine ⟨C, hC, hcard.trans ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hm : 1 ≤ C₀.card := by
    obtain ⟨T, hT, -⟩ := hC₀ ⟨0, hn1⟩
    exact Finset.card_pos.2 ⟨T, hT⟩
  have e : ((Xsc fam).ncard : ℝ) = (ll n : ℝ) * (n + 1) := by
    rw [card_Xsc fam hcov]; push_cast; ring
  rw [e]
  have := hN n C₀.card (le_of_max_le_left hn) hm
  calc c * Real.log ((ll n : ℝ) * (n + 1)) * ((kk n : ℝ) / ll n + C₀.card)
      = c * (Real.log ((ll n : ℝ) * (n + 1)) * ((kk n : ℝ) / ll n + C₀.card)) := by ring
    _ ≤ c * ((2 + δ) * Real.log n * C₀.card) := mul_le_mul_of_nonneg_left this hc.le
    _ = c * (2 + δ) * Real.log n * C₀.card := by ring
