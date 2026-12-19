-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_s72
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-19T07:38:00.184732+00:00
-- url     : https://prove2.me/submissions/f6f9a48c-a2a9-492a-a83b-d351548540cb

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_a4.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1776
import Theorems.hex_2b.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1777
import Theorems.hex_61.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1778
import Theorems.hex_6f.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1779
import Theorems.hex_da.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1780
import Theorems.hex_0f.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1781
import Theorems.hex_9f.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1782
import Theorems.hex_2d.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1783
import Theorems.hex_f0.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1784
import Theorems.hex_3f.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1785
import Theorems.hex_69.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1786
import Theorems.hex_4a.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1787
import Theorems.hex_5e.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1788
import Theorems.hex_78.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1789
import Theorems.hex_64.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1790
import Theorems.hex_46.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1791
import Theorems.hex_c3.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1792
import Theorems.hex_2f.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1793
import Theorems.hex_77.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1794
import Theorems.hex_a1.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1795
import Theorems.hex_94.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1796
import Theorems.hex_fe.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1797
import Theorems.hex_cb.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1798
import Theorems.hex_07.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1799
import Theorems.hex_71.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1800

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_s72` (blocks [52275500, 52276000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52275500 <= b) (hhi : b < 52276000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52275760 with h12 | h12
  · rcases Nat.lt_or_ge b 52275640 with h6 | h6
    · rcases Nat.lt_or_ge b 52275580 with h3 | h3
      · rcases Nat.lt_or_ge b 52275540 with h1 | h1
        · rcases Nat.lt_or_ge b 52275520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1776 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1777 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52275560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1778 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1779 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52275620 with h5 | h5
        · rcases Nat.lt_or_ge b 52275600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1780 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1781 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1782 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52275700 with h9 | h9
      · rcases Nat.lt_or_ge b 52275680 with h8 | h8
        · rcases Nat.lt_or_ge b 52275660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1783 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1784 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1785 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52275740 with h11 | h11
        · rcases Nat.lt_or_ge b 52275720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1786 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1787 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1788 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52275880 with h18 | h18
    · rcases Nat.lt_or_ge b 52275820 with h15 | h15
      · rcases Nat.lt_or_ge b 52275800 with h14 | h14
        · rcases Nat.lt_or_ge b 52275780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1789 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1790 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1791 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52275860 with h17 | h17
        · rcases Nat.lt_or_ge b 52275840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1792 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1793 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1794 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52275940 with h21 | h21
      · rcases Nat.lt_or_ge b 52275920 with h20 | h20
        · rcases Nat.lt_or_ge b 52275900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1795 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1796 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1797 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52275980 with h23 | h23
        · rcases Nat.lt_or_ge b 52275960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1798 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1799 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1800 b hb (by omega) (by omega)
