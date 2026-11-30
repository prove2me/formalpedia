-- Prove2me | solution 1 for CorrelatedAuctionComplexity.Main.dfpa_fixed_accuracy_membership
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:54:54.663821+00:00
-- url     : https://prove2.me/submissions/a394263d-272a-476f-8b98-42eb47cc7fd1

import Theorems.hex_7e.hex_15.Thm_CorrelatedAuctionComplexity_Main_eol_to_quasi_eol
import Theorems.hex_8c.hex_bf.Thm_CorrelatedAuctionComplexity_Main_quasi_eol_to_eol
import Theorems.hex_38.hex_6a.Thm_CorrelatedAuctionComplexity_Main_dfpa_to_quasi_eol
import Theorems.hex_24.hex_e1.Thm_CorrelatedAuctionComplexity_Main_dfpa_answer_in_P
import Theorems.hex_da.hex_11.Thm_CorrelatedAuctionComplexity_Main_dfpa_valid_in_P
import Theorems.hex_db.hex_e8.Thm_ContiguousCake597_Approximate_eol_total
import Theorems.hex_72.hex_1f.Thm_ConstrSOSP_searchReduces_trans

set_option autoImplicit false

open CorrelatedAuctionComplexity.Main

theorem eol_total_aux (s : Bits) (hs : EndOfLine.valid s) : ∃ t, EndOfLine.answer s t := by
  obtain ⟨f, g, _, _, hc⟩ := eol_to_quasi_eol
  obtain ⟨hv, ha⟩ := hc s hs
  obtain ⟨t, ht⟩ := ContiguousCake597.Approximate.eol_total (f s) hv
  exact ⟨_, ha t ht⟩

theorem pow_bound_aux (a : ℕ) : ∃ k : ℕ, ∀ x : ℕ, (x + a) ^ 6 ≤ x ^ k + k := by
  refine ⟨(a + 2) ^ 6 + 7, fun x => ?_⟩
  rcases Nat.lt_or_ge x 1 with hx | hx
  · have : x = 0 := by omega
    subst this
    have : a ^ 6 ≤ (a + 2) ^ 6 := Nat.pow_le_pow_left (by omega) 6
    simp only [zero_add]
    calc a ^ 6 ≤ (a + 2) ^ 6 + 7 := by omega
      _ ≤ 0 ^ ((a + 2) ^ 6 + 7) + ((a + 2) ^ 6 + 7) := Nat.le_add_left _ _
  · have h1 : x + a ≤ x * (1 + a) := by nlinarith
    have h2 : (x + a) ^ 6 ≤ x ^ 6 * (1 + a) ^ 6 := by
      calc (x + a) ^ 6 ≤ (x * (1 + a)) ^ 6 := Nat.pow_le_pow_left h1 6
        _ = x ^ 6 * (1 + a) ^ 6 := by ring
    rcases Nat.lt_or_ge x 2 with hx2 | hx2
    · have : x = 1 := by omega
      subst this
      have : (1 + a) ^ 6 ≤ (a + 2) ^ 6 := Nat.pow_le_pow_left (by omega) 6
      simp only [one_pow, one_mul] at h2 ⊢
      omega
    · have h3 : (1 + a) ^ 6 ≤ x ^ ((a + 2) ^ 6 + 1) := by
        calc (1 + a) ^ 6 ≤ (a + 2) ^ 6 := Nat.pow_le_pow_left (by omega) 6
          _ ≤ 2 ^ ((a + 2) ^ 6) := (Nat.lt_two_pow_self).le
          _ ≤ x ^ ((a + 2) ^ 6) := Nat.pow_le_pow_left hx2 _
          _ ≤ x ^ ((a + 2) ^ 6 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      calc (x + a) ^ 6 ≤ x ^ 6 * (1 + a) ^ 6 := h2
        _ ≤ x ^ 6 * x ^ ((a + 2) ^ 6 + 1) := Nat.mul_le_mul_left _ h3
        _ = x ^ ((a + 2) ^ 6 + 7) := by rw [← pow_add]; ring_nf
        _ ≤ x ^ ((a + 2) ^ 6 + 7) + ((a + 2) ^ 6 + 7) := Nat.le_add_right _ _

theorem solution (ε : ℚ) (hε : 0 < ε) : InPPAD (dAuctionSearch ε) := by
  have hred : CardinalMatching.SearchReduces (dAuctionSearch ε) EndOfLine :=
    ConstrSOSP.searchReduces_trans _ _ _ (dfpa_to_quasi_eol ε hε) quasi_eol_to_eol
  refine ⟨⟨?_, dfpa_answer_in_P ε hε, dfpa_valid_in_P ε hε, ?_⟩, hred⟩
  · obtain ⟨k, hk⟩ := pow_bound_aux ((encodeRat ε).length + 2)
    refine ⟨k, fun s t ht => ?_⟩
    have := ht.1
    unfold witnessBound at this
    have h2 := hk s.length
    rw [← add_assoc] at h2
    omega
  · intro s hs
    obtain ⟨f, g, _, _, hc⟩ := hred
    obtain ⟨hv, ha⟩ := hc s hs
    obtain ⟨t, ht⟩ := eol_total_aux (f s) hv
    exact ⟨_, ha t ht⟩
