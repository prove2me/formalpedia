-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_s37
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T14:45:03.029116+00:00
-- url     : https://prove2.me/submissions/a597a47d-c6ae-44c7-87cd-972c08affe42

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_01.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0901
import Theorems.hex_69.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0902
import Theorems.hex_46.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0903
import Theorems.hex_38.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0904
import Theorems.hex_b1.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0905
import Theorems.hex_a9.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0906
import Theorems.hex_6e.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0907
import Theorems.hex_8b.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0908
import Theorems.hex_ae.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0909
import Theorems.hex_5e.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0910
import Theorems.hex_4e.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0911
import Theorems.hex_57.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0912
import Theorems.hex_61.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0913
import Theorems.hex_bc.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0914
import Theorems.hex_2b.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0915
import Theorems.hex_69.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0916
import Theorems.hex_54.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0917
import Theorems.hex_dc.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0918
import Theorems.hex_1e.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0919
import Theorems.hex_92.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0920
import Theorems.hex_a5.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0921
import Theorems.hex_dd.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0922
import Theorems.hex_cb.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0923
import Theorems.hex_b2.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0924
import Theorems.hex_37.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0925

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_s37` (blocks [52258000, 52258500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52258000 <= b) (hhi : b < 52258500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52258260 with h12 | h12
  · rcases Nat.lt_or_ge b 52258140 with h6 | h6
    · rcases Nat.lt_or_ge b 52258080 with h3 | h3
      · rcases Nat.lt_or_ge b 52258040 with h1 | h1
        · rcases Nat.lt_or_ge b 52258020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0901 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0902 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52258060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0903 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0904 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52258120 with h5 | h5
        · rcases Nat.lt_or_ge b 52258100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0905 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0906 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0907 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52258200 with h9 | h9
      · rcases Nat.lt_or_ge b 52258180 with h8 | h8
        · rcases Nat.lt_or_ge b 52258160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0908 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0909 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0910 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52258240 with h11 | h11
        · rcases Nat.lt_or_ge b 52258220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0911 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0912 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0913 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52258380 with h18 | h18
    · rcases Nat.lt_or_ge b 52258320 with h15 | h15
      · rcases Nat.lt_or_ge b 52258300 with h14 | h14
        · rcases Nat.lt_or_ge b 52258280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0914 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0915 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0916 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52258360 with h17 | h17
        · rcases Nat.lt_or_ge b 52258340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0917 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0918 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0919 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52258440 with h21 | h21
      · rcases Nat.lt_or_ge b 52258420 with h20 | h20
        · rcases Nat.lt_or_ge b 52258400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0920 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0921 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0922 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52258480 with h23 | h23
        · rcases Nat.lt_or_ge b 52258460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0923 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0924 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k0925 b hb (by omega) (by omega)
