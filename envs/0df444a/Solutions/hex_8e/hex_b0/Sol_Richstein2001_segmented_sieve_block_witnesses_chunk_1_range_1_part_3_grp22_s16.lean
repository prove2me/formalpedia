-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_s16
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-16T14:01:18.01271+00:00
-- url     : https://prove2.me/submissions/00138f49-660d-4bb3-83fc-acfbd4f00928

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_2a.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0376
import Theorems.hex_20.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0377
import Theorems.hex_3b.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0378
import Theorems.hex_6c.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0379
import Theorems.hex_71.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0380
import Theorems.hex_b6.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0381
import Theorems.hex_05.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0382
import Theorems.hex_44.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0383
import Theorems.hex_4d.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0384
import Theorems.hex_ef.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0385
import Theorems.hex_f4.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0386
import Theorems.hex_52.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0387
import Theorems.hex_e4.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0388
import Theorems.hex_d7.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0389
import Theorems.hex_a5.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0390
import Theorems.hex_c6.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0391
import Theorems.hex_a2.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0392
import Theorems.hex_30.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0393
import Theorems.hex_66.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0394
import Theorems.hex_f9.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0395
import Theorems.hex_42.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0396
import Theorems.hex_99.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0397
import Theorems.hex_e1.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0398
import Theorems.hex_51.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0399
import Theorems.hex_e6.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0400

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_s16` (blocks [52847500, 52848000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52847500 <= b) (hhi : b < 52848000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52847760 with h12 | h12
  · rcases Nat.lt_or_ge b 52847640 with h6 | h6
    · rcases Nat.lt_or_ge b 52847580 with h3 | h3
      · rcases Nat.lt_or_ge b 52847540 with h1 | h1
        · rcases Nat.lt_or_ge b 52847520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0376 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0377 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52847560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0378 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0379 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52847620 with h5 | h5
        · rcases Nat.lt_or_ge b 52847600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0380 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0381 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0382 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52847700 with h9 | h9
      · rcases Nat.lt_or_ge b 52847680 with h8 | h8
        · rcases Nat.lt_or_ge b 52847660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0383 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0384 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0385 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52847740 with h11 | h11
        · rcases Nat.lt_or_ge b 52847720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0386 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0387 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0388 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52847880 with h18 | h18
    · rcases Nat.lt_or_ge b 52847820 with h15 | h15
      · rcases Nat.lt_or_ge b 52847800 with h14 | h14
        · rcases Nat.lt_or_ge b 52847780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0389 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0390 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0391 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52847860 with h17 | h17
        · rcases Nat.lt_or_ge b 52847840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0392 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0393 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0394 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52847940 with h21 | h21
      · rcases Nat.lt_or_ge b 52847920 with h20 | h20
        · rcases Nat.lt_or_ge b 52847900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0395 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0396 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0397 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52847980 with h23 | h23
        · rcases Nat.lt_or_ge b 52847960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0398 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0399 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0400 b hb (by omega) (by omega)
