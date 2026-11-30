-- Prove2me | solution 1 for cousin_semiprime_divisors_card
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-27T21:57:18.415537+00:00
-- url     : https://prove2.me/submissions/7faa8117-aa86-4136-a929-0138f951d9c1

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_08.hex_69.Thm_gap_semiprime_divisors
import Theorems.hex_ea.hex_45.Thm_gap_semiprime_four_iff

theorem solution (n : ℕ) (h : IsCousinSemiprime n) :
    (Nat.divisors n).card = 4 := by
  obtain ⟨p, hp, hq, rfl, hd⟩ :=
    gap_semiprime_divisors 4 n (by norm_num) ((gap_semiprime_four_iff n).mp h)
  rw [hd]
  have hp2 : 2 ≤ p := hp.two_le
  have hgt : p < p * (p + 4) := by nlinarith [hp.two_le, Nat.zero_le p]
  have hgt2 : p + 4 < p * (p + 4) := by nlinarith [hp.two_le, Nat.zero_le p]
  have hne1 : (1:ℕ) ∉ ({p, p + 4, p * (p + 4)} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hne2 : p ∉ ({p + 4, p * (p + 4)} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hne3 : (p + 4) ∉ ({p * (p + 4)} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  rw [Finset.card_insert_of_notMem hne1, Finset.card_insert_of_notMem hne2,
    Finset.card_insert_of_notMem hne3, Finset.card_singleton]
