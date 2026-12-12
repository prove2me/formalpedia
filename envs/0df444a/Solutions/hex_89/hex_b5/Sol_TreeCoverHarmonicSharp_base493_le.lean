-- Prove2me | solution 1 for TreeCoverHarmonicSharp.base493_le
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:07:38.645181+00:00
-- url     : https://prove2.me/submissions/1681682f-7e58-4a99-9874-90d58baba460

import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9

open TreeCoverHarmonicSharp

private theorem fuel_at_depth (f : Nat) : ∀ g k, f ≤ g → k ≤ 24 * 2^f →
    LHalfFuel f k = LHalfFuel g k := by
  induction f with
  | zero =>
    intro g k _ hk
    have h : k ≤ 24 := by simpa using hk
    cases g <;> simp [LHalfFuel, h]
  | succ f ih =>
    intro g k hg hk
    cases g with
    | zero => omega
    | succ g =>
      by_cases h : k ≤ 24
      · simp [LHalfFuel, h]
      · simp only [LHalfFuel, if_neg h]
        rw [ih g ((k + 1) / 2) (by omega) (by rw [Nat.pow_succ, ← Nat.mul_assoc] at hk; omega)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem checked_table : checkBase500 = true := by decide

theorem solution (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 493) :
    LHalf k * LHalf k ≤ 25 * k := by
  have ht := checked_table
  unfold checkBase500 at ht
  let hi := (k - 1) / 20
  let lo := (k - 1) % 20
  have h1 : hi ∈ List.range 25 := by
    rw [List.mem_range]
    dsimp [hi]
    omega
  have h2 : lo ∈ List.range 20 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hb := List.all_eq_true.mp (List.all_eq_true.mp ht hi h1) lo h2
  have hEq : 20 * hi + lo + 1 = k := by
    dsimp [hi, lo]
    omega
  simp only [hEq, decide_eq_true_eq] at hb
  have hFuel : LHalf k = LHalfFuel 5 k := by
    unfold LHalf
    by_cases h : 5 ≤ k
    · exact (fuel_at_depth 5 k k h (by change k ≤ 768; omega)).symm
    · have hf : k ≤ 24 * 2^k := by
        have hp := Nat.two_pow_pos k
        omega
      exact fuel_at_depth k 5 k (by omega) hf
  rw [hFuel]
  exact hb
