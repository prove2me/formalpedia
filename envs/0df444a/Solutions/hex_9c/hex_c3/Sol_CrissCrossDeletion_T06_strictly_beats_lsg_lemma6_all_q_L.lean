-- Prove2me | solution 1 for CrissCrossDeletion.T06_strictly_beats_lsg_lemma6_all_q_L
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:30:05.429941+00:00
-- url     : https://prove2.me/submissions/2307e71a-f27c-4fb3-8f7b-cbf5af1dca94

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ

open CrissCrossDeletion

theorem solution (q L : Nat) (hq : 2 ≤ q) (hL : 2 ≤ L) :
    L * L * (q - 1) * (q - 1) + 2 * q - 1 < q * q * (L * L) := by
  have hq' : ∃ d, q = d + 2 := ⟨q - 2, by omega⟩
  rcases hq' with ⟨d, rfl⟩
  have hsub : d + 2 - 1 = d + 1 := by omega
  rw [hsub]
  have hdiff : (d + 2) * (d + 2) = (d + 1) * (d + 1) + (2 * d + 3) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  rw [hdiff, Nat.add_mul]
  have hcomm : L * L * (d + 1) * (d + 1) = (d + 1) * (d + 1) * (L * L) := by
    rw [Nat.mul_assoc (L * L) (d + 1) (d + 1), Nat.mul_comm]
  rw [hcomm]
  have hL2 : 4 ≤ L * L := Nat.mul_le_mul hL hL
  have hmul : (2 * d + 3) * 4 ≤ (2 * d + 3) * (L * L) := Nat.mul_le_mul_left _ hL2
  omega
