-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_s48
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T03:38:11.989854+00:00
-- url     : https://prove2.me/submissions/ffa3b2fa-f8e2-492c-a3b2-dc77f610b9c2

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_fe.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1176
import Theorems.hex_8f.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1177
import Theorems.hex_23.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1178
import Theorems.hex_31.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1179
import Theorems.hex_ff.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1180
import Theorems.hex_d9.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1181
import Theorems.hex_60.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1182
import Theorems.hex_7f.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1183
import Theorems.hex_1f.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1184
import Theorems.hex_b2.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1185
import Theorems.hex_68.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1186
import Theorems.hex_00.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1187
import Theorems.hex_f0.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1188
import Theorems.hex_6f.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1189
import Theorems.hex_dc.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1190
import Theorems.hex_db.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1191
import Theorems.hex_12.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1192
import Theorems.hex_ec.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1193
import Theorems.hex_80.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1194
import Theorems.hex_ff.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1195
import Theorems.hex_94.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1196
import Theorems.hex_28.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1197
import Theorems.hex_0a.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1198
import Theorems.hex_5a.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1199
import Theorems.hex_7e.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1200

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_s48` (blocks [52423500, 52424000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52423500 <= b) (hhi : b < 52424000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52423760 with h12 | h12
  · rcases Nat.lt_or_ge b 52423640 with h6 | h6
    · rcases Nat.lt_or_ge b 52423580 with h3 | h3
      · rcases Nat.lt_or_ge b 52423540 with h1 | h1
        · rcases Nat.lt_or_ge b 52423520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1176 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1177 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52423560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1178 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1179 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52423620 with h5 | h5
        · rcases Nat.lt_or_ge b 52423600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1180 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1181 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1182 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52423700 with h9 | h9
      · rcases Nat.lt_or_ge b 52423680 with h8 | h8
        · rcases Nat.lt_or_ge b 52423660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1183 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1184 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1185 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52423740 with h11 | h11
        · rcases Nat.lt_or_ge b 52423720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1186 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1187 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1188 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52423880 with h18 | h18
    · rcases Nat.lt_or_ge b 52423820 with h15 | h15
      · rcases Nat.lt_or_ge b 52423800 with h14 | h14
        · rcases Nat.lt_or_ge b 52423780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1189 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1190 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1191 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52423860 with h17 | h17
        · rcases Nat.lt_or_ge b 52423840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1192 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1193 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1194 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52423940 with h21 | h21
      · rcases Nat.lt_or_ge b 52423920 with h20 | h20
        · rcases Nat.lt_or_ge b 52423900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1195 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1196 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1197 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52423980 with h23 | h23
        · rcases Nat.lt_or_ge b 52423960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1198 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1199 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k1200 b hb (by omega) (by omega)
