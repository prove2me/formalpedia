-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s46
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-16T19:37:44.093251+00:00
-- url     : https://prove2.me/submissions/c8911039-9397-48b8-9bb9-ed10ca20e808

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_35.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1126
import Theorems.hex_08.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1127
import Theorems.hex_d0.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1128
import Theorems.hex_38.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1129
import Theorems.hex_13.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1130
import Theorems.hex_97.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1131
import Theorems.hex_63.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1132
import Theorems.hex_3e.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1133
import Theorems.hex_a7.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1134
import Theorems.hex_90.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1135
import Theorems.hex_d6.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1136
import Theorems.hex_88.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1137
import Theorems.hex_5c.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1138
import Theorems.hex_af.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1139
import Theorems.hex_04.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1140
import Theorems.hex_88.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1141
import Theorems.hex_6f.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1142
import Theorems.hex_c9.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1143
import Theorems.hex_2a.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1144
import Theorems.hex_9d.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1145
import Theorems.hex_1f.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1146
import Theorems.hex_4f.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1147
import Theorems.hex_3d.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1148
import Theorems.hex_88.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1149
import Theorems.hex_de.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1150

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s46` (blocks [52742500, 52743000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52742500 <= b) (hhi : b < 52743000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52742760 with h12 | h12
  · rcases Nat.lt_or_ge b 52742640 with h6 | h6
    · rcases Nat.lt_or_ge b 52742580 with h3 | h3
      · rcases Nat.lt_or_ge b 52742540 with h1 | h1
        · rcases Nat.lt_or_ge b 52742520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1126 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1127 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52742560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1128 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1129 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52742620 with h5 | h5
        · rcases Nat.lt_or_ge b 52742600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1130 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1131 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1132 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52742700 with h9 | h9
      · rcases Nat.lt_or_ge b 52742680 with h8 | h8
        · rcases Nat.lt_or_ge b 52742660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1133 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1134 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1135 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52742740 with h11 | h11
        · rcases Nat.lt_or_ge b 52742720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1136 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1137 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1138 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52742880 with h18 | h18
    · rcases Nat.lt_or_ge b 52742820 with h15 | h15
      · rcases Nat.lt_or_ge b 52742800 with h14 | h14
        · rcases Nat.lt_or_ge b 52742780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1139 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1140 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1141 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52742860 with h17 | h17
        · rcases Nat.lt_or_ge b 52742840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1142 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1143 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1144 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52742940 with h21 | h21
      · rcases Nat.lt_or_ge b 52742920 with h20 | h20
        · rcases Nat.lt_or_ge b 52742900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1145 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1146 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1147 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52742980 with h23 | h23
        · rcases Nat.lt_or_ge b 52742960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1148 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1149 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k1150 b hb (by omega) (by omega)
