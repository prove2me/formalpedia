-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_s74
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-17T11:52:56.424481+00:00
-- url     : https://prove2.me/submissions/27e97ec1-4c8c-49ad-a0ff-fb6e01f2dec4

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_65.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1826
import Theorems.hex_cf.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1827
import Theorems.hex_c9.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1828
import Theorems.hex_d5.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1829
import Theorems.hex_8c.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1830
import Theorems.hex_c0.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1831
import Theorems.hex_67.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1832
import Theorems.hex_4b.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1833
import Theorems.hex_d6.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1834
import Theorems.hex_80.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1835
import Theorems.hex_ed.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1836
import Theorems.hex_39.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1837
import Theorems.hex_42.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1838
import Theorems.hex_62.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1839
import Theorems.hex_3c.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1840
import Theorems.hex_e8.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1841
import Theorems.hex_78.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1842
import Theorems.hex_f9.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1843
import Theorems.hex_c3.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1844
import Theorems.hex_59.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1845
import Theorems.hex_03.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1846
import Theorems.hex_24.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1847
import Theorems.hex_07.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1848
import Theorems.hex_f0.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1849
import Theorems.hex_03.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1850

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_s74` (blocks [52956500, 52957000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52956500 <= b) (hhi : b < 52957000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52956760 with h12 | h12
  · rcases Nat.lt_or_ge b 52956640 with h6 | h6
    · rcases Nat.lt_or_ge b 52956580 with h3 | h3
      · rcases Nat.lt_or_ge b 52956540 with h1 | h1
        · rcases Nat.lt_or_ge b 52956520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1826 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1827 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52956560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1828 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1829 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52956620 with h5 | h5
        · rcases Nat.lt_or_ge b 52956600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1830 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1831 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1832 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52956700 with h9 | h9
      · rcases Nat.lt_or_ge b 52956680 with h8 | h8
        · rcases Nat.lt_or_ge b 52956660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1833 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1834 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1835 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52956740 with h11 | h11
        · rcases Nat.lt_or_ge b 52956720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1836 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1837 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1838 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52956880 with h18 | h18
    · rcases Nat.lt_or_ge b 52956820 with h15 | h15
      · rcases Nat.lt_or_ge b 52956800 with h14 | h14
        · rcases Nat.lt_or_ge b 52956780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1839 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1840 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1841 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52956860 with h17 | h17
        · rcases Nat.lt_or_ge b 52956840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1842 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1843 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1844 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52956940 with h21 | h21
      · rcases Nat.lt_or_ge b 52956920 with h20 | h20
        · rcases Nat.lt_or_ge b 52956900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1845 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1846 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1847 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52956980 with h23 | h23
        · rcases Nat.lt_or_ge b 52956960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1848 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1849 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp24_k1850 b hb (by omega) (by omega)
