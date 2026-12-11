-- Prove2me | solution 2 for Airr_9CEV3D.hamming_zigzag_disjoint_y
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:55:52.502848+00:00
-- url     : https://prove2.me/submissions/f3df988b-a58e-4b25-9353-4c523f6e2755

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D

open Airr_9CEV3D

theorem solution (q y1 y2 : Nat) (hq : 4 ≤ q) (hy1 : y1 < q) (hy2 : y2 < q)
    (hd : y1 = y2 ∨ y1 + 1 = y2) :
    y1 ≠ (y2 + 2) % q ∧ (y1 + 1) % q ≠ (y2 + 2) % q := by
  by_cases h : y2 + 2 < q
  · rw [Nat.mod_eq_of_lt h]
    by_cases h1 : y1 + 1 < q
    · rw [Nat.mod_eq_of_lt h1]; omega
    · have : y1 + 1 = q := by omega
      rw [this, Nat.mod_self]; omega
  · have h3 : (y2 + 2) % q = y2 + 2 - q := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h3]
    by_cases h1 : y1 + 1 < q
    · rw [Nat.mod_eq_of_lt h1]; omega
    · have : y1 + 1 = q := by omega
      rw [this, Nat.mod_self]; omega
