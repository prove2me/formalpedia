-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_s20
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T14:39:18.719383+00:00
-- url     : https://prove2.me/submissions/bb9237bb-e1e7-423a-9f33-2e46b97fcaa2

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_e7.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0476
import Theorems.hex_54.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0477
import Theorems.hex_21.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0478
import Theorems.hex_43.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0479
import Theorems.hex_fa.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0480
import Theorems.hex_e6.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0481
import Theorems.hex_94.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0482
import Theorems.hex_62.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0483
import Theorems.hex_d5.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0484
import Theorems.hex_29.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0485
import Theorems.hex_88.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0486
import Theorems.hex_c4.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0487
import Theorems.hex_a5.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0488
import Theorems.hex_86.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0489
import Theorems.hex_ba.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0490
import Theorems.hex_62.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0491
import Theorems.hex_86.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0492
import Theorems.hex_a6.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0493
import Theorems.hex_f8.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0494
import Theorems.hex_35.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0495
import Theorems.hex_67.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0496
import Theorems.hex_81.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0497
import Theorems.hex_2c.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0498
import Theorems.hex_27.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0499
import Theorems.hex_3d.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0500

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_s20` (blocks [52449500, 52450000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52449500 <= b) (hhi : b < 52450000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52449760 with h12 | h12
  · rcases Nat.lt_or_ge b 52449640 with h6 | h6
    · rcases Nat.lt_or_ge b 52449580 with h3 | h3
      · rcases Nat.lt_or_ge b 52449540 with h1 | h1
        · rcases Nat.lt_or_ge b 52449520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0476 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0477 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52449560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0478 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0479 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52449620 with h5 | h5
        · rcases Nat.lt_or_ge b 52449600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0480 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0481 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0482 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52449700 with h9 | h9
      · rcases Nat.lt_or_ge b 52449680 with h8 | h8
        · rcases Nat.lt_or_ge b 52449660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0483 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0484 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0485 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52449740 with h11 | h11
        · rcases Nat.lt_or_ge b 52449720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0486 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0487 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0488 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52449880 with h18 | h18
    · rcases Nat.lt_or_ge b 52449820 with h15 | h15
      · rcases Nat.lt_or_ge b 52449800 with h14 | h14
        · rcases Nat.lt_or_ge b 52449780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0489 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0490 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0491 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52449860 with h17 | h17
        · rcases Nat.lt_or_ge b 52449840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0492 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0493 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0494 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52449940 with h21 | h21
      · rcases Nat.lt_or_ge b 52449920 with h20 | h20
        · rcases Nat.lt_or_ge b 52449900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0495 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0496 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0497 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52449980 with h23 | h23
        · rcases Nat.lt_or_ge b 52449960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0498 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0499 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0500 b hb (by omega) (by omega)
