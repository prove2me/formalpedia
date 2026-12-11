-- Prove2me | solution 1 for Airr_9CEV3D.hamming_zigzag_disjoint_y
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:55:43.289584+00:00
-- url     : https://prove2.me/submissions/b3e1aad4-2e9d-4fd1-8139-4b39571c82d2

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D

open Airr_9CEV3D

theorem solution (q y1 y2 : Nat) (hq : 4 ≤ q) (hy1 : y1 < q) (hy2 : y2 < q)
    (hd : y1 = y2 ∨ y1 + 1 = y2) :
    y1 ≠ (y2 + 2) % q ∧ (y1 + 1) % q ≠ (y2 + 2) % q := by
  have mod_step : ∀ x, x < 2 * q → (x % q = x ∧ x < q) ∨ (x % q = x - q ∧ q ≤ x) := by
    intro x hx
    rcases Nat.lt_or_ge x q with hlt | hge
    · left; exact ⟨Nat.mod_eq_of_lt hlt, hlt⟩
    · right
      have hlt2 : x - q < q := by omega
      exact ⟨by rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2], hge⟩
  rcases mod_step (y2 + 2) (by omega) with ⟨hm2, hl2⟩ | ⟨hm2, hg2⟩ <;>
  rcases mod_step (y1 + 1) (by omega) with ⟨hm1, hl1⟩ | ⟨hm1, hg1⟩ <;>
  rcases hd with rfl | hsucc <;>
  constructor <;> intro heq <;> rw [hm2] at heq <;> (try rw [hm1] at heq) <;> omega
