-- Prove2me | solution 1 for ShapiroKaramataAczelVascGeometry.all_N_doubly_stochastic_l2_contraction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:42:06.768239+00:00
-- url     : https://prove2.me/submissions/e6b0c745-bdba-4859-8458-1618b68eeba9

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1
import Theorems.hex_bd.hex_83.Thm_ShapiroKaramataAczelVascGeometry_sq_nonneg_int
import Theorems.hex_be.hex_32.Thm_ShapiroKaramataAczelVascGeometry_sum1_congr
import Theorems.hex_e5.hex_90.Thm_ShapiroKaramataAczelVascGeometry_sum1_mul_left
import Theorems.hex_9f.hex_fa.Thm_ShapiroKaramataAczelVascGeometry_sum1_nonneg
import Theorems.hex_8d.hex_ba.Thm_ShapiroKaramataAczelVascGeometry_sum1_swap
import Theorems.hex_ee.hex_63.Thm_ShapiroKaramataAczelVascGeometry_sumPairs_nonneg

open ShapiroKaramataAczelVascGeometry

theorem solution (P : Nat → Nat → Int) (x : Nat → Int) (W : Int) (N : Nat)
    (hnnP : ∀ i j, 1 ≤ i → i ≤ N → 1 ≤ j → j ≤ N → 0 ≤ P i j)
    (hrow : ∀ i, 1 ≤ i → i ≤ N → sum1 (fun j => P i j) N = W)
    (hcol : ∀ j, 1 ≤ j → j ≤ N → sum1 (fun i => P i j) N = W) :
    W ^ 2 * sum1 (fun j => x j ^ 2) N
        - sum1 (fun i => (sum1 (fun j => P i j * x j) N) ^ 2) N
      = sum1 (fun i => sumPairs (fun j k => P i j * P i k * (x j - x k) ^ 2) N) N ∧
    sum1 (fun i => (sum1 (fun j => P i j * x j) N) ^ 2) N
      ≤ W ^ 2 * sum1 (fun j => x j ^ 2) N := by
  -- Step 1: Per-row weighted Jensen SOS identity
  have hrow_id : ∀ (p : Nat → Int) (m : Nat),
      sum1 p m * sum1 (fun j => p j * x j ^ 2) m - (sum1 (fun j => p j * x j) m) ^ 2
        = sumPairs (fun j k => p j * p k * (x j - x k) ^ 2) m := by
    intro p m
    induction m with
    | zero => simp [sum1, sumPairs]
    | succ r ihr =>
      rw [sum1, sum1, sum1, sumPairs, ← ihr]
      have hline : ∀ (a b : Int) (k : Nat),
          sum1 (fun j => p j * a * (x j - b) ^ 2) k
            = a * sum1 (fun j => p j * x j ^ 2) k - 2 * a * b * sum1 (fun j => p j * x j) k
              + a * b ^ 2 * sum1 p k := by
        intro a b k
        induction k with
        | zero => simp [sum1]
        | succ t iht => rw [sum1, sum1, sum1, sum1, iht]; grind
      rw [hline (p (r + 1)) (x (r + 1)) r]; grind
  -- Step 2: Sum per-row identity over i = 1..N using row sums = W
  have hsum_rows :
      sum1 (fun i => W * sum1 (fun j => P i j * x j ^ 2) N - (sum1 (fun j => P i j * x j) N) ^ 2) N
        = sum1 (fun i => sumPairs (fun j k => P i j * P i k * (x j - x k) ^ 2) N) N := by
    apply sum1_congr N
    intro i hi1 hiN
    rw [← hrow i hi1 hiN]
    exact hrow_id (P i) N
  -- Step 3: Split sum of difference and swap double sum using column sums = W
  have hsplit : ∀ (f g : Nat → Int) (m : Nat),
      sum1 (fun i => f i - g i) m = sum1 f m - sum1 g m := by
    intro f g m
    induction m with
    | zero => simp [sum1]
    | succ r ihr => rw [sum1, sum1, sum1, ihr]; omega
  rw [hsplit] at hsum_rows
  have hswap : sum1 (fun i => W * sum1 (fun j => P i j * x j ^ 2) N) N = W ^ 2 * sum1 (fun j => x j ^ 2) N := by
    rw [← sum1_mul_left W (fun i => sum1 (fun j => P i j * x j ^ 2) N) N]
    rw [sum1_swap (fun i j => P i j * x j ^ 2) N N]
    have hinner : sum1 (fun j => sum1 (fun i => P i j * x j ^ 2) N) N
        = sum1 (fun j => W * x j ^ 2) N := by
      apply sum1_congr N
      intro j hj1 hjN
      have hfac : ∀ m : Nat, sum1 (fun i => P i j * x j ^ 2) m = sum1 (fun i => P i j) m * x j ^ 2 := by
        intro m
        induction m with
        | zero => simp [sum1]
        | succ r ihr => rw [sum1, sum1, ihr]; grind
      rw [hfac N, hcol j hj1 hjN]
    rw [hinner, ← sum1_mul_left W (fun j => x j ^ 2) N]; grind
  rw [hswap] at hsum_rows
  have hnn : 0 ≤ sum1 (fun i => sumPairs (fun j k => P i j * P i k * (x j - x k) ^ 2) N) N :=
    sum1_nonneg N (fun i hi1 hiN =>
      sumPairs_nonneg N (fun j k hj1 hjk hkN =>
        Int.mul_nonneg
          (Int.mul_nonneg (hnnP i j hi1 hiN hj1 (by omega)) (hnnP i k hi1 hiN (by omega) hkN))
          (sq_nonneg_int _)))
  exact ⟨hsum_rows, by omega⟩
