-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_s18
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-19T01:41:14.974934+00:00
-- url     : https://prove2.me/submissions/356c2aca-1862-459f-8e7e-c25dd6bf41ba

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_a5.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0426
import Theorems.hex_03.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0427
import Theorems.hex_fd.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0428
import Theorems.hex_11.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0429
import Theorems.hex_a0.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0430
import Theorems.hex_7b.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0431
import Theorems.hex_a3.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0432
import Theorems.hex_fa.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0433
import Theorems.hex_ea.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0434
import Theorems.hex_8a.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0435
import Theorems.hex_86.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0436
import Theorems.hex_f5.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0437
import Theorems.hex_57.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0438
import Theorems.hex_1d.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0439
import Theorems.hex_3a.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0440
import Theorems.hex_f4.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0441
import Theorems.hex_72.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0442
import Theorems.hex_f8.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0443
import Theorems.hex_31.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0444
import Theorems.hex_39.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0445
import Theorems.hex_01.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0446
import Theorems.hex_ca.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0447
import Theorems.hex_4c.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0448
import Theorems.hex_e0.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0449
import Theorems.hex_e7.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0450

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_s18` (blocks [53128500, 53129000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 53128500 <= b) (hhi : b < 53129000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 53128760 with h12 | h12
  · rcases Nat.lt_or_ge b 53128640 with h6 | h6
    · rcases Nat.lt_or_ge b 53128580 with h3 | h3
      · rcases Nat.lt_or_ge b 53128540 with h1 | h1
        · rcases Nat.lt_or_ge b 53128520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0426 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0427 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 53128560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0428 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0429 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53128620 with h5 | h5
        · rcases Nat.lt_or_ge b 53128600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0430 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0431 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0432 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53128700 with h9 | h9
      · rcases Nat.lt_or_ge b 53128680 with h8 | h8
        · rcases Nat.lt_or_ge b 53128660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0433 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0434 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0435 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53128740 with h11 | h11
        · rcases Nat.lt_or_ge b 53128720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0436 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0437 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0438 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 53128880 with h18 | h18
    · rcases Nat.lt_or_ge b 53128820 with h15 | h15
      · rcases Nat.lt_or_ge b 53128800 with h14 | h14
        · rcases Nat.lt_or_ge b 53128780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0439 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0440 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0441 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53128860 with h17 | h17
        · rcases Nat.lt_or_ge b 53128840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0442 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0443 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0444 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53128940 with h21 | h21
      · rcases Nat.lt_or_ge b 53128920 with h20 | h20
        · rcases Nat.lt_or_ge b 53128900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0445 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0446 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0447 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53128980 with h23 | h23
        · rcases Nat.lt_or_ge b 53128960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0448 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0449 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k0450 b hb (by omega) (by omega)
