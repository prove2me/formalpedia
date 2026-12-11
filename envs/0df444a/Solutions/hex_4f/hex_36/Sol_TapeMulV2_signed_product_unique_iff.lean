-- Prove2me | solution 1 for TapeMulV2.signed_product_unique_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:02:16.012619+00:00
-- url     : https://prove2.me/submissions/313d625c-adf0-44b5-8371-75d208f40816

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem solution (B M : Nat) (a b a' b' : Int)
    (ha : a.natAbs ≤ B) (hb : b.natAbs ≤ B)
    (ha' : a'.natAbs ≤ B) (hb' : b'.natAbs ≤ B)
    (hM : 2 * B ^ 2 < M) (hcong : (M : Int) ∣ (a * b - a' * b')) :
    a * b = a' * b' := by
  have hab : (a * b).natAbs ≤ B * B := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul ha hb
  have hab' : (a' * b').natAbs ≤ B * B := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul ha' hb'
  have hB2 : B ^ 2 = B * B := Nat.pow_two B
  have hdiff : (a * b - a' * b').natAbs < M := by omega
  rcases hcong with ⟨q, hq⟩
  by_cases hq0 : q = 0
  · subst hq0; omega
  · have hq1 : 1 ≤ q.natAbs := by omega
    have hge : M ≤ (a * b - a' * b').natAbs := by
      have habs := congrArg Int.natAbs hq
      rw [Int.natAbs_mul] at habs
      have hMabs : (M : Int).natAbs = M := Int.natAbs_natCast M
      rw [hMabs] at habs
      calc M = M * 1 := (Nat.mul_one M).symm
        _ ≤ M * q.natAbs := Nat.mul_le_mul_left M hq1
        _ = (a * b - a' * b').natAbs := habs.symm
    omega
