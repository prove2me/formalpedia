-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s76
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T06:25:25.259011+00:00
-- url     : https://prove2.me/submissions/45bd6f97-9e7b-4758-a9a1-dcb993c40cdb

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_4d.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1876
import Theorems.hex_a4.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1877
import Theorems.hex_5a.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1878
import Theorems.hex_11.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1879
import Theorems.hex_b2.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1880
import Theorems.hex_e8.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1881
import Theorems.hex_26.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1882
import Theorems.hex_34.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1883
import Theorems.hex_6d.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1884
import Theorems.hex_20.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1885
import Theorems.hex_91.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1886
import Theorems.hex_c5.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1887
import Theorems.hex_26.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1888
import Theorems.hex_1d.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1889
import Theorems.hex_7d.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1890
import Theorems.hex_d3.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1891
import Theorems.hex_fc.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1892
import Theorems.hex_4d.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1893
import Theorems.hex_ea.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1894
import Theorems.hex_c8.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1895
import Theorems.hex_67.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1896
import Theorems.hex_37.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1897
import Theorems.hex_36.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1898
import Theorems.hex_69.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1899
import Theorems.hex_d6.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1900

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s76` (blocks [52317500, 52318000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52317500 <= b) (hhi : b < 52318000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52317760 with h12 | h12
  · rcases Nat.lt_or_ge b 52317640 with h6 | h6
    · rcases Nat.lt_or_ge b 52317580 with h3 | h3
      · rcases Nat.lt_or_ge b 52317540 with h1 | h1
        · rcases Nat.lt_or_ge b 52317520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1876 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1877 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52317560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1878 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1879 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52317620 with h5 | h5
        · rcases Nat.lt_or_ge b 52317600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1880 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1881 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1882 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52317700 with h9 | h9
      · rcases Nat.lt_or_ge b 52317680 with h8 | h8
        · rcases Nat.lt_or_ge b 52317660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1883 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1884 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1885 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52317740 with h11 | h11
        · rcases Nat.lt_or_ge b 52317720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1886 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1887 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1888 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52317880 with h18 | h18
    · rcases Nat.lt_or_ge b 52317820 with h15 | h15
      · rcases Nat.lt_or_ge b 52317800 with h14 | h14
        · rcases Nat.lt_or_ge b 52317780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1889 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1890 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1891 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52317860 with h17 | h17
        · rcases Nat.lt_or_ge b 52317840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1892 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1893 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1894 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52317940 with h21 | h21
      · rcases Nat.lt_or_ge b 52317920 with h20 | h20
        · rcases Nat.lt_or_ge b 52317900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1895 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1896 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1897 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52317980 with h23 | h23
        · rcases Nat.lt_or_ge b 52317960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1898 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1899 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1900 b hb (by omega) (by omega)
