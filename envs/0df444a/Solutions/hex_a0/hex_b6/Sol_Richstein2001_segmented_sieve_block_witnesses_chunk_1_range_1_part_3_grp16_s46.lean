-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_s46
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T14:12:21.804492+00:00
-- url     : https://prove2.me/submissions/c420d51f-6f55-455a-9b41-f7b82b45ff8d

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_4c.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1126
import Theorems.hex_1c.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1127
import Theorems.hex_21.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1128
import Theorems.hex_6d.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1129
import Theorems.hex_15.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1130
import Theorems.hex_ed.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1131
import Theorems.hex_2a.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1132
import Theorems.hex_4a.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1133
import Theorems.hex_e2.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1134
import Theorems.hex_77.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1135
import Theorems.hex_ae.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1136
import Theorems.hex_3b.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1137
import Theorems.hex_73.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1138
import Theorems.hex_f7.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1139
import Theorems.hex_e8.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1140
import Theorems.hex_21.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1141
import Theorems.hex_f8.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1142
import Theorems.hex_56.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1143
import Theorems.hex_ff.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1144
import Theorems.hex_38.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1145
import Theorems.hex_81.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1146
import Theorems.hex_f0.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1147
import Theorems.hex_d1.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1148
import Theorems.hex_e0.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1149
import Theorems.hex_44.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1150

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_s46` (blocks [52622500, 52623000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52622500 <= b) (hhi : b < 52623000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52622760 with h12 | h12
  · rcases Nat.lt_or_ge b 52622640 with h6 | h6
    · rcases Nat.lt_or_ge b 52622580 with h3 | h3
      · rcases Nat.lt_or_ge b 52622540 with h1 | h1
        · rcases Nat.lt_or_ge b 52622520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1126 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1127 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52622560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1128 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1129 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52622620 with h5 | h5
        · rcases Nat.lt_or_ge b 52622600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1130 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1131 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1132 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52622700 with h9 | h9
      · rcases Nat.lt_or_ge b 52622680 with h8 | h8
        · rcases Nat.lt_or_ge b 52622660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1133 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1134 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1135 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52622740 with h11 | h11
        · rcases Nat.lt_or_ge b 52622720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1136 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1137 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1138 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52622880 with h18 | h18
    · rcases Nat.lt_or_ge b 52622820 with h15 | h15
      · rcases Nat.lt_or_ge b 52622800 with h14 | h14
        · rcases Nat.lt_or_ge b 52622780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1139 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1140 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1141 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52622860 with h17 | h17
        · rcases Nat.lt_or_ge b 52622840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1142 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1143 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1144 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52622940 with h21 | h21
      · rcases Nat.lt_or_ge b 52622920 with h20 | h20
        · rcases Nat.lt_or_ge b 52622900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1145 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1146 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1147 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52622980 with h23 | h23
        · rcases Nat.lt_or_ge b 52622960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1148 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1149 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1150 b hb (by omega) (by omega)
