-- Prove2me | solution 2 for TransitiveTournamentPGST.universal_gap_lt_two_over_n
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:24:10.749456+00:00
-- url     : https://prove2.me/submissions/05d46be5-ae11-45a1-86b5-579b7427c637

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem solution (q a b : Nat) (hq : q ≥ 3) (hb : b ≥ 1) (hdelta : 2 * a ≤ b) :
    16 * a * a < 2 * b * b * q * (q + 3) := by
  have hm : (2 * a) * (2 * a) ≤ b * b := Nat.mul_le_mul hdelta hdelta
  have h4eq : (2 * a) * (2 * a) = 4 * (a * a) := by
    calc (2 * a) * (2 * a) = 2 * (a * (2 * a)) := Nat.mul_assoc _ _ _
    _ = 2 * (2 * (a * a)) := by rw [← Nat.mul_assoc a 2 a, Nat.mul_comm a 2, Nat.mul_assoc 2 a a]
    _ = 4 * (a * a) := by rw [← Nat.mul_assoc]
  have h16eq : 16 * a * a = 4 * (4 * (a * a)) := by
    calc 16 * a * a = 16 * (a * a) := Nat.mul_assoc _ _ _
    _ = (4 * 4) * (a * a) := rfl
    _ = 4 * (4 * (a * a)) := Nat.mul_assoc _ _ _
  have h2 : 16 * a * a ≤ 4 * (b * b) := by
    rw [h16eq, ← h4eq]
    exact Nat.mul_le_mul_left 4 hm
  have hq3 : 18 ≤ q * (q + 3) := by
    have : 3 * 6 ≤ q * (q + 3) := Nat.mul_le_mul hq (by omega)
    omega
  have hb2 : 1 ≤ b * b := Nat.mul_le_mul hb hb
  have h3 : 4 * (b * b) < 2 * (b * b) * (q * (q + 3)) := by
    have hge : 2 * (b * b) * 18 ≤ 2 * (b * b) * (q * (q + 3)) := Nat.mul_le_mul_left _ hq3
    omega
  have h4 : 2 * (b * b) * (q * (q + 3)) = 2 * b * b * q * (q + 3) := by
    calc 2 * (b * b) * (q * (q + 3))
        = (2 * b * b) * (q * (q + 3)) := by rw [Nat.mul_assoc 2 b b]
      _ = 2 * b * b * q * (q + 3) := (Nat.mul_assoc _ _ _).symm
  omega
