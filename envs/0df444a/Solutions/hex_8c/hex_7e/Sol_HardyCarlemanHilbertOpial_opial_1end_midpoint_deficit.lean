-- Prove2me | solution 1 for HardyCarlemanHilbertOpial.opial_1end_midpoint_deficit
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:40:02.314918+00:00
-- url     : https://prove2.me/submissions/2c0eb0a4-10e8-4a9b-8cfc-e57924dc8e5d

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H
import Theorems.hex_8f.hex_1d.Thm_HardyCarlemanHilbertOpial_opial_1end_left_deficit
import Theorems.hex_59.hex_19.Thm_HardyCarlemanHilbertOpial_opial_1end_right_deficit
import Theorems.hex_a0.hex_91.Thm_HardyCarlemanHilbertOpial_sum1_add_mul

open HardyCarlemanHilbertOpial

theorem solution (d : Nat → Int) (N : Nat) :
    2 * (N : Int) * sum1 (fun k => d k ^ 2) N
        - 2 * sum1 (fun k => (((sum1 d (k - 1)).natAbs : Int) + ((sum1 d k).natAbs : Int))
              * ((d k).natAbs : Int)) N
      = 2 * sum1 (fun k =>
          ((sum1 (fun j => ((d j).natAbs : Int)) (k - 1) + sum1 (fun j => ((d j).natAbs : Int)) k)
            - (((sum1 d (k - 1)).natAbs : Int) + ((sum1 d k).natAbs : Int)))
          * ((d k).natAbs : Int)) N
        + 2 * sumPairs (fun i j => (((d i).natAbs : Int) - ((d j).natAbs : Int)) ^ 2) N ∧
    sum1 (fun k => (((sum1 d (k - 1)).natAbs : Int) + ((sum1 d k).natAbs : Int))
        * ((d k).natAbs : Int)) N
      ≤ (N : Int) * sum1 (fun k => d k ^ 2) N := by
  have ⟨hid_r, hr⟩ := opial_1end_right_deficit d N
  have ⟨hid_l, hl⟩ := opial_1end_left_deficit d N
  have hsum := sum1_add_mul
    (fun k => ((sum1 d (k - 1)).natAbs : Int))
    (fun k => ((sum1 d k).natAbs : Int))
    (fun k => ((d k).natAbs : Int)) N
  have hdef_sum : sum1 (fun k =>
      ((sum1 (fun j => ((d j).natAbs : Int)) (k - 1) + sum1 (fun j => ((d j).natAbs : Int)) k)
        - (((sum1 d (k - 1)).natAbs : Int) + ((sum1 d k).natAbs : Int)))
      * ((d k).natAbs : Int)) N
      = sum1 (fun k => (sum1 (fun j => ((d j).natAbs : Int)) (k - 1)
            - ((sum1 d (k - 1)).natAbs : Int)) * ((d k).natAbs : Int)) N
        + sum1 (fun k => (sum1 (fun j => ((d j).natAbs : Int)) k
            - ((sum1 d k).natAbs : Int)) * ((d k).natAbs : Int)) N := by
    clear hid_r hr hid_l hl hsum
    induction N with
    | zero => simp [sum1]
    | succ m ih => simp only [sum1, ih]; grind
  constructor
  · rw [hsum, hdef_sum]; grind
  · rw [hsum]; grind
