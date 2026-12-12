-- Prove2me | solution 2 for MatroidHStarCore.int_binomial_theorem
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:37:13.642141+00:00
-- url     : https://prove2.me/submissions/02a55be9-8aff-48ab-b0b1-8610c56cb365

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W
import Theorems.hex_82.hex_85.Thm_MatroidHStarCore_binom_eq_zero_of_lt
import Theorems.hex_17.hex_79.Thm_MatroidHStarCore_sumRange_congr
import Theorems.hex_45.hex_71.Thm_MatroidHStarCore_sumRange_mul_right

open MatroidHStarCore

theorem solution (m : Nat) (x y : Int) :
    (x + y) ^ m = sumRange (m + 1) (fun r => (binom m r : Int) * x ^ r * y ^ (m - r)) := by
  induction m with
  | zero => simp [sumRange, binom]
  | succ m ih =>
    rw [Int.pow_succ, ih, Int.mul_add, ← sumRange_mul_right, ← sumRange_mul_right]
    have hsplit : ∀ k, k ≤ m + 1 →
        sumRange (k + 1) (fun r => (binom (m + 1) r : Int) * x ^ r * y ^ (m + 1 - r)) =
        sumRange k (fun r => (binom m r : Int) * x ^ r * y ^ (m - r) * x) +
        sumRange (k + 1) (fun r => if r ≤ m then (binom m r : Int) * x ^ r * y ^ (m - r) * y else 0) := by
      intro k hk
      induction k with
      | zero =>
        simp [sumRange, binom, Int.pow_succ]
      | succ k ihk =>
        have ihk' := ihk (by omega)
        -- Unfold ONLY the outermost sumRange step on both sides!
        change sumRange (k + 1) (fun r => (binom (m + 1) r : Int) * x ^ r * y ^ (m + 1 - r)) +
            (binom (m + 1) (k + 1) : Int) * x ^ (k + 1) * y ^ (m + 1 - (k + 1)) =
          (sumRange k (fun r => (binom m r : Int) * x ^ r * y ^ (m - r) * x) +
            (binom m k : Int) * x ^ k * y ^ (m - k) * x) +
          (sumRange (k + 1) (fun r => if r ≤ m then (binom m r : Int) * x ^ r * y ^ (m - r) * y else 0) +
            if k + 1 ≤ m then (binom m (k + 1) : Int) * x ^ (k + 1) * y ^ (m - (k + 1)) * y else 0)
        rw [ihk']
        have hstep : (binom (m + 1) (k + 1) : Int) * x ^ (k + 1) * y ^ (m + 1 - (k + 1)) =
            (binom m k : Int) * x ^ k * y ^ (m - k) * x +
            (if k + 1 ≤ m then (binom m (k + 1) : Int) * x ^ (k + 1) * y ^ (m - (k + 1)) * y else 0) := by
          simp only [binom, Int.natCast_add, Int.add_mul]
          have hterm1 : (binom m k : Int) * x ^ (k + 1) * y ^ (m + 1 - (k + 1)) =
              (binom m k : Int) * x ^ k * y ^ (m - k) * x := by
            have hsub : m + 1 - (k + 1) = m - k := by omega
            rw [hsub, Int.pow_succ]
            ac_rfl
          rw [hterm1]
          by_cases hkm : k + 1 ≤ m
          · simp only [hkm, ↓reduceIte]
            have hsub2 : m + 1 - (k + 1) = (m - (k + 1)) + 1 := by omega
            have hterm2 : (binom m (k + 1) : Int) * x ^ (k + 1) * y ^ (m + 1 - (k + 1)) =
                (binom m (k + 1) : Int) * x ^ (k + 1) * y ^ (m - (k + 1)) * y := by
              rw [hsub2, Int.pow_succ y (m - (k + 1))]; ac_rfl
            rw [hterm2]
          · simp only [hkm, ↓reduceIte, binom_eq_zero_of_lt m (k + 1) (by omega), Int.natCast_zero, Int.zero_mul, Int.add_zero]
        rw [hstep]
        omega
    rw [hsplit (m + 1) (Nat.le_refl _)]
    have htail : sumRange (m + 2) (fun r => if r ≤ m then (binom m r : Int) * x ^ r * y ^ (m - r) * y else 0) =
        sumRange (m + 1) (fun r => (binom m r : Int) * x ^ r * y ^ (m - r) * y) := by
      change sumRange (m + 1) (fun r => if r ≤ m then (binom m r : Int) * x ^ r * y ^ (m - r) * y else 0) +
          (if m + 1 ≤ m then (binom m (m + 1) : Int) * x ^ (m + 1) * y ^ (m - (m + 1)) * y else 0) =
        sumRange (m + 1) (fun r => (binom m r : Int) * x ^ r * y ^ (m - r) * y)
      have hnot : ¬(m + 1 ≤ m) := by omega
      simp only [hnot, ↓reduceIte, Int.add_zero]
      apply sumRange_congr
      intro i hi
      have hle : i ≤ m := by omega
      simp only [hle, ↓reduceIte]
    rw [htail]
