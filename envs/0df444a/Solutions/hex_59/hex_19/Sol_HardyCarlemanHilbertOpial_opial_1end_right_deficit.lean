-- Prove2me | solution 1 for HardyCarlemanHilbertOpial.opial_1end_right_deficit
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:38:51.328592+00:00
-- url     : https://prove2.me/submissions/9761074a-6161-419c-8490-214b43723c5c

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H
import Theorems.hex_83.hex_3c.Thm_HardyCarlemanHilbertOpial_abs_int_sq
import Theorems.hex_7c.hex_5a.Thm_HardyCarlemanHilbertOpial_abs_sum1_le_sum1_abs
import Theorems.hex_c4.hex_20.Thm_HardyCarlemanHilbertOpial_lagrange_sum1_identity
import Theorems.hex_29.hex_4b.Thm_HardyCarlemanHilbertOpial_partial_sum_right_sq_identity
import Theorems.hex_01.hex_bb.Thm_HardyCarlemanHilbertOpial_sq_nonneg_int
import Theorems.hex_41.hex_6d.Thm_HardyCarlemanHilbertOpial_sum1_nonneg
import Theorems.hex_fa.hex_99.Thm_HardyCarlemanHilbertOpial_sum1_sub_mul
import Theorems.hex_c2.hex_8f.Thm_HardyCarlemanHilbertOpial_sumPairs_nonneg

open HardyCarlemanHilbertOpial

theorem solution (d : Nat → Int) (N : Nat) :
    ((N : Int) + 1) * sum1 (fun k => d k ^ 2) N
        - 2 * sum1 (fun k => ((sum1 d k).natAbs : Int) * ((d k).natAbs : Int)) N
      = 2 * sum1 (fun k => (sum1 (fun j => ((d j).natAbs : Int)) k
            - ((sum1 d k).natAbs : Int)) * ((d k).natAbs : Int)) N
        + sumPairs (fun i j => (((d i).natAbs : Int) - ((d j).natAbs : Int)) ^ 2) N ∧
    2 * sum1 (fun k => ((sum1 d k).natAbs : Int) * ((d k).natAbs : Int)) N
      ≤ ((N : Int) + 1) * sum1 (fun k => d k ^ 2) N := by
  let g : Nat → Int := fun k => ((d k).natAbs : Int)
  have hsq : sum1 (fun k => d k ^ 2) N = sum1 (fun k => g k ^ 2) N := by
    induction N with
    | zero => rfl
    | succ m ih => simp only [sum1, ih, g, abs_int_sq]
  have hlag := lagrange_sum1_identity g N
  have htel := partial_sum_right_sq_identity g N
  have hdiff := sum1_sub_mul (fun k => sum1 g k) (fun k => ((sum1 d k).natAbs : Int)) g N
  have hid : ((N : Int) + 1) * sum1 (fun k => d k ^ 2) N
      - 2 * sum1 (fun k => ((sum1 d k).natAbs : Int) * ((d k).natAbs : Int)) N
      = 2 * sum1 (fun k => (sum1 g k - ((sum1 d k).natAbs : Int)) * g k) N
        + sumPairs (fun i j => (g i - g j) ^ 2) N := by
    rw [hsq, hdiff]; grind
  refine ⟨hid, ?_⟩
  have hnn1 : 0 ≤ sum1 (fun k => (sum1 g k - ((sum1 d k).natAbs : Int)) * g k) N :=
    sum1_nonneg (fun k _ =>
      Int.mul_nonneg (by dsimp only [g]; have := abs_sum1_le_sum1_abs d k; omega) (Int.natCast_nonneg _)) N
  have hnn2 : 0 ≤ sumPairs (fun i j => (g i - g j) ^ 2) N :=
    sumPairs_nonneg (fun _ _ _ _ => sq_nonneg_int _) N
  omega
