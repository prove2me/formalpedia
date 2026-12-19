-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_s28
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T00:32:02.850699+00:00
-- url     : https://prove2.me/submissions/75b50ab0-77cf-42c0-a5fe-b442695d4c2b

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_17.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0676
import Theorems.hex_2a.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0677
import Theorems.hex_8c.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0678
import Theorems.hex_72.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0679
import Theorems.hex_9c.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0680
import Theorems.hex_96.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0681
import Theorems.hex_27.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0682
import Theorems.hex_a4.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0683
import Theorems.hex_b0.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0684
import Theorems.hex_8c.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0685
import Theorems.hex_b5.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0686
import Theorems.hex_96.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0687
import Theorems.hex_77.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0688
import Theorems.hex_41.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0689
import Theorems.hex_87.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0690
import Theorems.hex_c7.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0691
import Theorems.hex_74.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0692
import Theorems.hex_62.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0693
import Theorems.hex_75.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0694
import Theorems.hex_29.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0695
import Theorems.hex_29.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0696
import Theorems.hex_64.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0697
import Theorems.hex_92.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0698
import Theorems.hex_73.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0699
import Theorems.hex_62.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0700

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_s28` (blocks [52213500, 52214000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52213500 <= b) (hhi : b < 52214000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52213760 with h12 | h12
  · rcases Nat.lt_or_ge b 52213640 with h6 | h6
    · rcases Nat.lt_or_ge b 52213580 with h3 | h3
      · rcases Nat.lt_or_ge b 52213540 with h1 | h1
        · rcases Nat.lt_or_ge b 52213520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0676 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0677 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52213560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0678 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0679 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52213620 with h5 | h5
        · rcases Nat.lt_or_ge b 52213600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0680 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0681 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0682 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52213700 with h9 | h9
      · rcases Nat.lt_or_ge b 52213680 with h8 | h8
        · rcases Nat.lt_or_ge b 52213660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0683 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0684 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0685 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52213740 with h11 | h11
        · rcases Nat.lt_or_ge b 52213720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0686 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0687 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0688 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52213880 with h18 | h18
    · rcases Nat.lt_or_ge b 52213820 with h15 | h15
      · rcases Nat.lt_or_ge b 52213800 with h14 | h14
        · rcases Nat.lt_or_ge b 52213780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0689 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0690 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0691 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52213860 with h17 | h17
        · rcases Nat.lt_or_ge b 52213840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0692 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0693 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0694 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52213940 with h21 | h21
      · rcases Nat.lt_or_ge b 52213920 with h20 | h20
        · rcases Nat.lt_or_ge b 52213900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0695 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0696 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0697 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52213980 with h23 | h23
        · rcases Nat.lt_or_ge b 52213960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0698 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0699 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k0700 b hb (by omega) (by omega)
