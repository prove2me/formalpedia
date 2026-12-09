-- Prove2me | solution 1 for ChamberDagSignCore.nonempty_flag_targets_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:51:57.583537+00:00
-- url     : https://prove2.me/submissions/e5d5b592-b67f-4e60-9610-05255cb45579

import Definitions.hex_59.hex_a2.Def_ChamberDagSignCore_96DTVT

open ChamberDagSignCore

theorem solution (r : Nat) :
    maskCount r = 2 ^ r ∧ (1 ≤ maskCount r ∧ maskCount r - 1 = 2 ^ r - 1) := by
  have hpow : maskCount r = 2 ^ r := by
    induction r with
    | zero => rfl
    | succ r ih =>
      unfold maskCount
      rw [ih, Nat.pow_succ, Nat.mul_comm]
  have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
  refine ⟨hpow, ?_, ?_⟩
  · rw [hpow]; exact hpos
  · rw [hpow]
