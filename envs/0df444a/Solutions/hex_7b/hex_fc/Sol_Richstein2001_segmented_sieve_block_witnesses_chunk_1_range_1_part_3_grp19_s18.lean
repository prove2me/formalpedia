-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s18
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-16T14:06:22.863472+00:00
-- url     : https://prove2.me/submissions/047bff6d-8650-45db-8504-c85b5fcb5c20

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_a5.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0426
import Theorems.hex_a9.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0427
import Theorems.hex_91.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0428
import Theorems.hex_3b.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0429
import Theorems.hex_81.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0430
import Theorems.hex_f5.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0431
import Theorems.hex_ca.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0432
import Theorems.hex_ce.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0433
import Theorems.hex_af.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0434
import Theorems.hex_e7.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0435
import Theorems.hex_c4.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0436
import Theorems.hex_e4.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0437
import Theorems.hex_30.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0438
import Theorems.hex_ba.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0439
import Theorems.hex_0a.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0440
import Theorems.hex_f0.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0441
import Theorems.hex_98.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0442
import Theorems.hex_5d.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0443
import Theorems.hex_60.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0444
import Theorems.hex_6f.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0445
import Theorems.hex_fd.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0446
import Theorems.hex_15.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0447
import Theorems.hex_05.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0448
import Theorems.hex_c6.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0449
import Theorems.hex_dc.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0450

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s18` (blocks [52728500, 52729000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52728500 <= b) (hhi : b < 52729000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52728760 with h12 | h12
  · rcases Nat.lt_or_ge b 52728640 with h6 | h6
    · rcases Nat.lt_or_ge b 52728580 with h3 | h3
      · rcases Nat.lt_or_ge b 52728540 with h1 | h1
        · rcases Nat.lt_or_ge b 52728520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0426 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0427 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52728560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0428 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0429 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52728620 with h5 | h5
        · rcases Nat.lt_or_ge b 52728600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0430 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0431 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0432 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52728700 with h9 | h9
      · rcases Nat.lt_or_ge b 52728680 with h8 | h8
        · rcases Nat.lt_or_ge b 52728660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0433 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0434 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0435 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52728740 with h11 | h11
        · rcases Nat.lt_or_ge b 52728720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0436 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0437 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0438 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52728880 with h18 | h18
    · rcases Nat.lt_or_ge b 52728820 with h15 | h15
      · rcases Nat.lt_or_ge b 52728800 with h14 | h14
        · rcases Nat.lt_or_ge b 52728780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0439 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0440 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0441 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52728860 with h17 | h17
        · rcases Nat.lt_or_ge b 52728840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0442 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0443 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0444 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52728940 with h21 | h21
      · rcases Nat.lt_or_ge b 52728920 with h20 | h20
        · rcases Nat.lt_or_ge b 52728900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0445 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0446 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0447 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52728980 with h23 | h23
        · rcases Nat.lt_or_ge b 52728960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0448 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0449 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_k0450 b hb (by omega) (by omega)
