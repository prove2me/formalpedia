-- Prove2me | solution 1 for Immanant3CycleRG.explicit_rouche_threshold_dominance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:02:29.739638+00:00
-- url     : https://prove2.me/submissions/86e7e527-0251-4c23-b59e-276c7a9b2959

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem solution (w s : Nat) (hw : 1 ≤ w)
    (hs : 4 * w * w * 9 ^ w ≤ s) :
    16 * w * w ≤ 2 * s + 1 ∧ 8 * w * w * 9 ^ w < 2 * s + 1 := by
  have h9 : 9 ≤ 9 ^ w := by
    cases w with
    | zero => omega
    | succ k =>
      have h1 : 1 ≤ 9 ^ k := Nat.one_le_pow k 9 (by decide)
      have h2 : 9 ^ (k + 1) = 9 ^ k * 9 := Nat.pow_succ 9 k
      omega
  have h2s : 8 * w * w * 9 ^ w ≤ 2 * s := by
    have hmul : 2 * (4 * w * w * 9 ^ w) ≤ 2 * s := Nat.mul_le_mul_left 2 hs
    have h8 : 2 * (4 * w * w * 9 ^ w) = 8 * w * w * 9 ^ w := by
      rw [← Nat.mul_assoc 2 (4 * w * w) (9 ^ w), ← Nat.mul_assoc 2 (4 * w) w,
          ← Nat.mul_assoc 2 4 w]
    omega
  have hpow : 16 * w * w ≤ 8 * w * w * 9 ^ w := by
    have h1 : 2 ≤ 9 ^ w := by omega
    have h2 : 8 * (w * w) * 2 ≤ 8 * (w * w) * 9 ^ w := Nat.mul_le_mul_left (8 * (w * w)) h1
    have hl : 16 * w * w = 8 * (w * w) * 2 := by
      rw [Nat.mul_comm (8 * (w * w)) 2, ← Nat.mul_assoc 2 8 (w * w), ← Nat.mul_assoc 16 w w]
    have hr : 8 * w * w * 9 ^ w = 8 * (w * w) * 9 ^ w := by
      rw [Nat.mul_assoc 8 w w]
    omega
  exact ⟨by omega, by omega⟩
