-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s27
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-19T00:32:47.2721+00:00
-- url     : https://prove2.me/submissions/b65247f3-bc4b-4a7a-b0dd-9826476bc01a

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_a8.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0651
import Theorems.hex_f7.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0652
import Theorems.hex_b4.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0653
import Theorems.hex_8a.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0654
import Theorems.hex_63.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0655
import Theorems.hex_0c.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0656
import Theorems.hex_2b.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0657
import Theorems.hex_72.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0658
import Theorems.hex_ca.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0659
import Theorems.hex_40.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0660
import Theorems.hex_39.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0661
import Theorems.hex_a5.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0662
import Theorems.hex_69.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0663
import Theorems.hex_80.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0664
import Theorems.hex_20.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0665
import Theorems.hex_13.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0666
import Theorems.hex_9d.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0667
import Theorems.hex_ba.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0668
import Theorems.hex_36.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0669
import Theorems.hex_01.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0670
import Theorems.hex_bb.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0671
import Theorems.hex_43.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0672
import Theorems.hex_f7.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0673
import Theorems.hex_80.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0674
import Theorems.hex_aa.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0675

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s27` (blocks [53093000, 53093500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 53093000 <= b) (hhi : b < 53093500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 53093260 with h12 | h12
  · rcases Nat.lt_or_ge b 53093140 with h6 | h6
    · rcases Nat.lt_or_ge b 53093080 with h3 | h3
      · rcases Nat.lt_or_ge b 53093040 with h1 | h1
        · rcases Nat.lt_or_ge b 53093020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0651 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0652 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 53093060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0653 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0654 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53093120 with h5 | h5
        · rcases Nat.lt_or_ge b 53093100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0655 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0656 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0657 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53093200 with h9 | h9
      · rcases Nat.lt_or_ge b 53093180 with h8 | h8
        · rcases Nat.lt_or_ge b 53093160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0658 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0659 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0660 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53093240 with h11 | h11
        · rcases Nat.lt_or_ge b 53093220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0661 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0662 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0663 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 53093380 with h18 | h18
    · rcases Nat.lt_or_ge b 53093320 with h15 | h15
      · rcases Nat.lt_or_ge b 53093300 with h14 | h14
        · rcases Nat.lt_or_ge b 53093280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0664 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0665 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0666 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53093360 with h17 | h17
        · rcases Nat.lt_or_ge b 53093340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0667 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0668 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0669 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53093440 with h21 | h21
      · rcases Nat.lt_or_ge b 53093420 with h20 | h20
        · rcases Nat.lt_or_ge b 53093400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0670 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0671 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0672 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53093480 with h23 | h23
        · rcases Nat.lt_or_ge b 53093460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0673 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0674 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0675 b hb (by omega) (by omega)
