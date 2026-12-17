-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_s20
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-17T02:49:08.332586+00:00
-- url     : https://prove2.me/submissions/c8536df7-af23-483f-9927-7e52b4029e6c

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_41.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0476
import Theorems.hex_52.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0477
import Theorems.hex_a1.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0478
import Theorems.hex_67.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0479
import Theorems.hex_5a.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0480
import Theorems.hex_52.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0481
import Theorems.hex_9b.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0482
import Theorems.hex_87.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0483
import Theorems.hex_57.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0484
import Theorems.hex_74.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0485
import Theorems.hex_a9.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0486
import Theorems.hex_70.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0487
import Theorems.hex_f0.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0488
import Theorems.hex_ff.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0489
import Theorems.hex_ec.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0490
import Theorems.hex_f0.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0491
import Theorems.hex_da.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0492
import Theorems.hex_41.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0493
import Theorems.hex_88.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0494
import Theorems.hex_37.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0495
import Theorems.hex_f2.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0496
import Theorems.hex_4b.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0497
import Theorems.hex_51.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0498
import Theorems.hex_75.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0499
import Theorems.hex_61.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0500

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_s20` (blocks [52929500, 52930000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52929500 <= b) (hhi : b < 52930000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52929760 with h12 | h12
  · rcases Nat.lt_or_ge b 52929640 with h6 | h6
    · rcases Nat.lt_or_ge b 52929580 with h3 | h3
      · rcases Nat.lt_or_ge b 52929540 with h1 | h1
        · rcases Nat.lt_or_ge b 52929520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0476 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0477 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52929560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0478 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0479 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52929620 with h5 | h5
        · rcases Nat.lt_or_ge b 52929600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0480 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0481 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0482 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52929700 with h9 | h9
      · rcases Nat.lt_or_ge b 52929680 with h8 | h8
        · rcases Nat.lt_or_ge b 52929660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0483 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0484 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0485 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52929740 with h11 | h11
        · rcases Nat.lt_or_ge b 52929720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0486 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0487 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0488 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52929880 with h18 | h18
    · rcases Nat.lt_or_ge b 52929820 with h15 | h15
      · rcases Nat.lt_or_ge b 52929800 with h14 | h14
        · rcases Nat.lt_or_ge b 52929780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0489 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0490 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0491 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52929860 with h17 | h17
        · rcases Nat.lt_or_ge b 52929840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0492 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0493 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0494 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52929940 with h21 | h21
      · rcases Nat.lt_or_ge b 52929920 with h20 | h20
        · rcases Nat.lt_or_ge b 52929900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0495 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0496 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0497 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52929980 with h23 | h23
        · rcases Nat.lt_or_ge b 52929960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0498 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0499 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k0500 b hb (by omega) (by omega)
