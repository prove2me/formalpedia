-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_s42
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-16T05:06:55.61864+00:00
-- url     : https://prove2.me/submissions/8fa5e914-2f18-4323-a474-280536525726

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_ab.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1313
import Theorems.hex_84.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1314
import Theorems.hex_e5.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1315
import Theorems.hex_23.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1316
import Theorems.hex_ef.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1317
import Theorems.hex_41.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1318
import Theorems.hex_7b.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1319
import Theorems.hex_72.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1320
import Theorems.hex_bd.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1321
import Theorems.hex_23.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1322
import Theorems.hex_7e.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1323
import Theorems.hex_89.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1324
import Theorems.hex_b9.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1325
import Theorems.hex_51.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1326
import Theorems.hex_e1.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1327
import Theorems.hex_53.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1328
import Theorems.hex_ce.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1329
import Theorems.hex_cf.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1330
import Theorems.hex_6f.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1331
import Theorems.hex_91.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1332
import Theorems.hex_4c.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1333
import Theorems.hex_69.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1334
import Theorems.hex_18.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1335
import Theorems.hex_12.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1336
import Theorems.hex_4e.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1337
import Theorems.hex_20.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1338
import Theorems.hex_d9.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1339
import Theorems.hex_32.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1340
import Theorems.hex_3d.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1341
import Theorems.hex_6c.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1342
import Theorems.hex_54.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1343
import Theorems.hex_1d.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1344

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_s42` (blocks [50036460, 50037100)) to 32 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50036460 <= b) (hhi : b < 50037100) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50036780 with h15 | h15
  · rcases Nat.lt_or_ge b 50036620 with h7 | h7
    · rcases Nat.lt_or_ge b 50036540 with h3 | h3
      · rcases Nat.lt_or_ge b 50036500 with h1 | h1
        · rcases Nat.lt_or_ge b 50036480 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1313 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1314 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50036520 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1315 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1316 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50036580 with h5 | h5
        · rcases Nat.lt_or_ge b 50036560 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1317 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1318 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50036600 with h6 | h6
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1319 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1320 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50036700 with h11 | h11
      · rcases Nat.lt_or_ge b 50036660 with h9 | h9
        · rcases Nat.lt_or_ge b 50036640 with h8 | h8
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1321 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1322 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50036680 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1323 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1324 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50036740 with h13 | h13
        · rcases Nat.lt_or_ge b 50036720 with h12 | h12
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1325 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1326 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50036760 with h14 | h14
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1327 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1328 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50036940 with h23 | h23
    · rcases Nat.lt_or_ge b 50036860 with h19 | h19
      · rcases Nat.lt_or_ge b 50036820 with h17 | h17
        · rcases Nat.lt_or_ge b 50036800 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1329 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1330 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50036840 with h18 | h18
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1331 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1332 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50036900 with h21 | h21
        · rcases Nat.lt_or_ge b 50036880 with h20 | h20
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1333 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1334 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50036920 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1335 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1336 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50037020 with h27 | h27
      · rcases Nat.lt_or_ge b 50036980 with h25 | h25
        · rcases Nat.lt_or_ge b 50036960 with h24 | h24
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1337 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1338 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50037000 with h26 | h26
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1339 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1340 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50037060 with h29 | h29
        · rcases Nat.lt_or_ge b 50037040 with h28 | h28
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1341 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1342 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50037080 with h30 | h30
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1343 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k1344 b hb (by omega) (by omega)
