-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_s58
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-17T09:10:10.190483+00:00
-- url     : https://prove2.me/submissions/d7abdd98-7fec-4129-b771-fd8170d07ca9

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_2c.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1426
import Theorems.hex_d9.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1427
import Theorems.hex_7e.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1428
import Theorems.hex_0e.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1429
import Theorems.hex_6b.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1430
import Theorems.hex_53.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1431
import Theorems.hex_75.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1432
import Theorems.hex_9e.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1433
import Theorems.hex_0a.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1434
import Theorems.hex_44.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1435
import Theorems.hex_3c.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1436
import Theorems.hex_f9.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1437
import Theorems.hex_60.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1438
import Theorems.hex_2a.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1439
import Theorems.hex_b6.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1440
import Theorems.hex_75.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1441
import Theorems.hex_b2.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1442
import Theorems.hex_a5.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1443
import Theorems.hex_47.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1444
import Theorems.hex_72.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1445
import Theorems.hex_bd.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1446
import Theorems.hex_c8.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1447
import Theorems.hex_f4.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1448
import Theorems.hex_d8.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1449
import Theorems.hex_5e.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1450

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_s58` (blocks [52948500, 52949000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52948500 <= b) (hhi : b < 52949000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52948760 with h12 | h12
  · rcases Nat.lt_or_ge b 52948640 with h6 | h6
    · rcases Nat.lt_or_ge b 52948580 with h3 | h3
      · rcases Nat.lt_or_ge b 52948540 with h1 | h1
        · rcases Nat.lt_or_ge b 52948520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1426 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1427 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52948560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1428 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1429 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52948620 with h5 | h5
        · rcases Nat.lt_or_ge b 52948600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1430 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1431 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1432 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52948700 with h9 | h9
      · rcases Nat.lt_or_ge b 52948680 with h8 | h8
        · rcases Nat.lt_or_ge b 52948660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1433 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1434 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1435 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52948740 with h11 | h11
        · rcases Nat.lt_or_ge b 52948720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1436 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1437 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1438 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52948880 with h18 | h18
    · rcases Nat.lt_or_ge b 52948820 with h15 | h15
      · rcases Nat.lt_or_ge b 52948800 with h14 | h14
        · rcases Nat.lt_or_ge b 52948780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1439 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1440 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1441 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52948860 with h17 | h17
        · rcases Nat.lt_or_ge b 52948840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1442 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1443 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1444 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52948940 with h21 | h21
      · rcases Nat.lt_or_ge b 52948920 with h20 | h20
        · rcases Nat.lt_or_ge b 52948900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1445 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1446 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1447 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52948980 with h23 | h23
        · rcases Nat.lt_or_ge b 52948960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1448 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1449 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1450 b hb (by omega) (by omega)
