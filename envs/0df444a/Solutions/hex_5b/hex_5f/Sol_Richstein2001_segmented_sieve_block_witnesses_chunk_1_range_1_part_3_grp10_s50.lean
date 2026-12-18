-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s50
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T08:25:45.562944+00:00
-- url     : https://prove2.me/submissions/6893bd04-4e84-480c-8a4b-bdf70c552682

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_44.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1226
import Theorems.hex_f7.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1227
import Theorems.hex_b4.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1228
import Theorems.hex_1b.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1229
import Theorems.hex_92.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1230
import Theorems.hex_e8.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1231
import Theorems.hex_ce.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1232
import Theorems.hex_08.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1233
import Theorems.hex_c4.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1234
import Theorems.hex_52.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1235
import Theorems.hex_06.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1236
import Theorems.hex_14.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1237
import Theorems.hex_2c.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1238
import Theorems.hex_90.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1239
import Theorems.hex_f2.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1240
import Theorems.hex_a3.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1241
import Theorems.hex_52.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1242
import Theorems.hex_f7.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1243
import Theorems.hex_6e.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1244
import Theorems.hex_04.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1245
import Theorems.hex_1b.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1246
import Theorems.hex_6b.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1247
import Theorems.hex_69.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1248
import Theorems.hex_17.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1249
import Theorems.hex_c5.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1250

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s50` (blocks [52384500, 52385000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52384500 <= b) (hhi : b < 52385000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52384760 with h12 | h12
  · rcases Nat.lt_or_ge b 52384640 with h6 | h6
    · rcases Nat.lt_or_ge b 52384580 with h3 | h3
      · rcases Nat.lt_or_ge b 52384540 with h1 | h1
        · rcases Nat.lt_or_ge b 52384520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1226 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1227 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52384560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1228 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1229 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52384620 with h5 | h5
        · rcases Nat.lt_or_ge b 52384600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1230 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1231 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1232 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52384700 with h9 | h9
      · rcases Nat.lt_or_ge b 52384680 with h8 | h8
        · rcases Nat.lt_or_ge b 52384660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1233 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1234 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1235 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52384740 with h11 | h11
        · rcases Nat.lt_or_ge b 52384720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1236 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1237 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1238 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52384880 with h18 | h18
    · rcases Nat.lt_or_ge b 52384820 with h15 | h15
      · rcases Nat.lt_or_ge b 52384800 with h14 | h14
        · rcases Nat.lt_or_ge b 52384780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1239 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1240 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1241 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52384860 with h17 | h17
        · rcases Nat.lt_or_ge b 52384840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1242 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1243 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1244 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52384940 with h21 | h21
      · rcases Nat.lt_or_ge b 52384920 with h20 | h20
        · rcases Nat.lt_or_ge b 52384900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1245 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1246 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1247 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52384980 with h23 | h23
        · rcases Nat.lt_or_ge b 52384960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1248 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1249 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1250 b hb (by omega) (by omega)
