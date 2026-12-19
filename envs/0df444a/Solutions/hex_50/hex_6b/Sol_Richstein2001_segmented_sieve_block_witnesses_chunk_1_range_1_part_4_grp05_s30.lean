-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_s30
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-19T07:45:53.202266+00:00
-- url     : https://prove2.me/submissions/e76d7ff6-ccbb-4d9e-a325-cbe8777e3171

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_04.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0726
import Theorems.hex_d4.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0727
import Theorems.hex_0e.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0728
import Theorems.hex_3f.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0729
import Theorems.hex_f7.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0730
import Theorems.hex_65.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0731
import Theorems.hex_4d.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0732
import Theorems.hex_4b.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0733
import Theorems.hex_29.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0734
import Theorems.hex_b6.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0735
import Theorems.hex_1e.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0736
import Theorems.hex_05.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0737
import Theorems.hex_1d.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0738
import Theorems.hex_50.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0739
import Theorems.hex_5e.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0740
import Theorems.hex_ba.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0741
import Theorems.hex_c3.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0742
import Theorems.hex_e1.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0743
import Theorems.hex_c6.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0744
import Theorems.hex_51.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0745
import Theorems.hex_00.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0746
import Theorems.hex_e0.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0747
import Theorems.hex_64.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0748
import Theorems.hex_ee.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0749
import Theorems.hex_55.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0750

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_s30` (blocks [53174500, 53175000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 53174500 <= b) (hhi : b < 53175000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 53174760 with h12 | h12
  · rcases Nat.lt_or_ge b 53174640 with h6 | h6
    · rcases Nat.lt_or_ge b 53174580 with h3 | h3
      · rcases Nat.lt_or_ge b 53174540 with h1 | h1
        · rcases Nat.lt_or_ge b 53174520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0726 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0727 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 53174560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0728 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0729 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53174620 with h5 | h5
        · rcases Nat.lt_or_ge b 53174600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0730 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0731 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0732 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53174700 with h9 | h9
      · rcases Nat.lt_or_ge b 53174680 with h8 | h8
        · rcases Nat.lt_or_ge b 53174660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0733 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0734 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0735 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53174740 with h11 | h11
        · rcases Nat.lt_or_ge b 53174720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0736 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0737 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0738 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 53174880 with h18 | h18
    · rcases Nat.lt_or_ge b 53174820 with h15 | h15
      · rcases Nat.lt_or_ge b 53174800 with h14 | h14
        · rcases Nat.lt_or_ge b 53174780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0739 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0740 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0741 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53174860 with h17 | h17
        · rcases Nat.lt_or_ge b 53174840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0742 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0743 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0744 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53174940 with h21 | h21
      · rcases Nat.lt_or_ge b 53174920 with h20 | h20
        · rcases Nat.lt_or_ge b 53174900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0745 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0746 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0747 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53174980 with h23 | h23
        · rcases Nat.lt_or_ge b 53174960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0748 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0749 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k0750 b hb (by omega) (by omega)
