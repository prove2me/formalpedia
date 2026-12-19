-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_s42
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-19T11:54:43.417602+00:00
-- url     : https://prove2.me/submissions/ed86eec9-4780-4f15-ba24-3916987a466e

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_a4.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1026
import Theorems.hex_29.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1027
import Theorems.hex_ae.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1028
import Theorems.hex_b8.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1029
import Theorems.hex_2b.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1030
import Theorems.hex_4d.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1031
import Theorems.hex_4c.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1032
import Theorems.hex_0c.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1033
import Theorems.hex_59.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1034
import Theorems.hex_dc.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1035
import Theorems.hex_05.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1036
import Theorems.hex_d2.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1037
import Theorems.hex_5c.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1038
import Theorems.hex_95.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1039
import Theorems.hex_0d.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1040
import Theorems.hex_c3.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1041
import Theorems.hex_0f.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1042
import Theorems.hex_13.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1043
import Theorems.hex_e2.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1044
import Theorems.hex_f4.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1045
import Theorems.hex_92.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1046
import Theorems.hex_e1.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1047
import Theorems.hex_ec.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1048
import Theorems.hex_a5.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1049
import Theorems.hex_72.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1050

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_s42` (blocks [53300500, 53301000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 53300500 <= b) (hhi : b < 53301000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 53300760 with h12 | h12
  · rcases Nat.lt_or_ge b 53300640 with h6 | h6
    · rcases Nat.lt_or_ge b 53300580 with h3 | h3
      · rcases Nat.lt_or_ge b 53300540 with h1 | h1
        · rcases Nat.lt_or_ge b 53300520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1026 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1027 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 53300560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1028 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1029 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53300620 with h5 | h5
        · rcases Nat.lt_or_ge b 53300600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1030 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1031 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1032 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53300700 with h9 | h9
      · rcases Nat.lt_or_ge b 53300680 with h8 | h8
        · rcases Nat.lt_or_ge b 53300660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1033 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1034 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1035 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53300740 with h11 | h11
        · rcases Nat.lt_or_ge b 53300720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1036 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1037 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1038 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 53300880 with h18 | h18
    · rcases Nat.lt_or_ge b 53300820 with h15 | h15
      · rcases Nat.lt_or_ge b 53300800 with h14 | h14
        · rcases Nat.lt_or_ge b 53300780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1039 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1040 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1041 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53300860 with h17 | h17
        · rcases Nat.lt_or_ge b 53300840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1042 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1043 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1044 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53300940 with h21 | h21
      · rcases Nat.lt_or_ge b 53300920 with h20 | h20
        · rcases Nat.lt_or_ge b 53300900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1045 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1046 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1047 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53300980 with h23 | h23
        · rcases Nat.lt_or_ge b 53300960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1048 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1049 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1050 b hb (by omega) (by omega)
