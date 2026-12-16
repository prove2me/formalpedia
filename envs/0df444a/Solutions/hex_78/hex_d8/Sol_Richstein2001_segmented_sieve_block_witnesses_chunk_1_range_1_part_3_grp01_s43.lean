-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_s43
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-16T21:34:45.704774+00:00
-- url     : https://prove2.me/submissions/dac79e85-3606-472d-a099-ae1191062aac

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_16.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1051
import Theorems.hex_11.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1052
import Theorems.hex_59.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1053
import Theorems.hex_a6.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1054
import Theorems.hex_d9.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1055
import Theorems.hex_1b.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1056
import Theorems.hex_0f.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1057
import Theorems.hex_e3.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1058
import Theorems.hex_85.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1059
import Theorems.hex_d8.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1060
import Theorems.hex_06.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1061
import Theorems.hex_8d.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1062
import Theorems.hex_25.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1063
import Theorems.hex_f4.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1064
import Theorems.hex_19.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1065
import Theorems.hex_c3.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1066
import Theorems.hex_9e.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1067
import Theorems.hex_bf.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1068
import Theorems.hex_03.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1069
import Theorems.hex_2a.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1070
import Theorems.hex_71.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1071
import Theorems.hex_5a.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1072
import Theorems.hex_78.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1073
import Theorems.hex_a0.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1074
import Theorems.hex_6d.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1075

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_s43` (blocks [52021000, 52021500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52021000 <= b) (hhi : b < 52021500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52021260 with h12 | h12
  · rcases Nat.lt_or_ge b 52021140 with h6 | h6
    · rcases Nat.lt_or_ge b 52021080 with h3 | h3
      · rcases Nat.lt_or_ge b 52021040 with h1 | h1
        · rcases Nat.lt_or_ge b 52021020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1051 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1052 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52021060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1053 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1054 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52021120 with h5 | h5
        · rcases Nat.lt_or_ge b 52021100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1055 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1056 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1057 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52021200 with h9 | h9
      · rcases Nat.lt_or_ge b 52021180 with h8 | h8
        · rcases Nat.lt_or_ge b 52021160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1058 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1059 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1060 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52021240 with h11 | h11
        · rcases Nat.lt_or_ge b 52021220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1061 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1062 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1063 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52021380 with h18 | h18
    · rcases Nat.lt_or_ge b 52021320 with h15 | h15
      · rcases Nat.lt_or_ge b 52021300 with h14 | h14
        · rcases Nat.lt_or_ge b 52021280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1064 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1065 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1066 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52021360 with h17 | h17
        · rcases Nat.lt_or_ge b 52021340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1067 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1068 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1069 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52021440 with h21 | h21
      · rcases Nat.lt_or_ge b 52021420 with h20 | h20
        · rcases Nat.lt_or_ge b 52021400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1070 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1071 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1072 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52021480 with h23 | h23
        · rcases Nat.lt_or_ge b 52021460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1073 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1074 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1075 b hb (by omega) (by omega)
