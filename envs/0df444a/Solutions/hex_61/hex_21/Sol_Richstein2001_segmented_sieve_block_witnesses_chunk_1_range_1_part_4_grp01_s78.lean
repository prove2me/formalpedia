-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_s78
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-19T00:13:27.077185+00:00
-- url     : https://prove2.me/submissions/0e766b06-4353-4687-83a2-f675c3adbf54

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_b7.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1926
import Theorems.hex_77.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1927
import Theorems.hex_17.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1928
import Theorems.hex_68.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1929
import Theorems.hex_26.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1930
import Theorems.hex_49.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1931
import Theorems.hex_be.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1932
import Theorems.hex_d7.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1933
import Theorems.hex_84.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1934
import Theorems.hex_00.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1935
import Theorems.hex_d2.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1936
import Theorems.hex_d1.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1937
import Theorems.hex_8c.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1938
import Theorems.hex_39.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1939
import Theorems.hex_f5.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1940
import Theorems.hex_ba.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1941
import Theorems.hex_79.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1942
import Theorems.hex_9b.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1943
import Theorems.hex_2f.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1944
import Theorems.hex_0a.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1945
import Theorems.hex_e7.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1946
import Theorems.hex_f8.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1947
import Theorems.hex_28.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1948
import Theorems.hex_05.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1949
import Theorems.hex_70.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1950

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_s78` (blocks [53038500, 53039000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 53038500 <= b) (hhi : b < 53039000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 53038760 with h12 | h12
  · rcases Nat.lt_or_ge b 53038640 with h6 | h6
    · rcases Nat.lt_or_ge b 53038580 with h3 | h3
      · rcases Nat.lt_or_ge b 53038540 with h1 | h1
        · rcases Nat.lt_or_ge b 53038520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1926 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1927 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 53038560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1928 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1929 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53038620 with h5 | h5
        · rcases Nat.lt_or_ge b 53038600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1930 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1931 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1932 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53038700 with h9 | h9
      · rcases Nat.lt_or_ge b 53038680 with h8 | h8
        · rcases Nat.lt_or_ge b 53038660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1933 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1934 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1935 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53038740 with h11 | h11
        · rcases Nat.lt_or_ge b 53038720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1936 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1937 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1938 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 53038880 with h18 | h18
    · rcases Nat.lt_or_ge b 53038820 with h15 | h15
      · rcases Nat.lt_or_ge b 53038800 with h14 | h14
        · rcases Nat.lt_or_ge b 53038780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1939 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1940 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1941 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53038860 with h17 | h17
        · rcases Nat.lt_or_ge b 53038840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1942 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1943 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1944 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53038940 with h21 | h21
      · rcases Nat.lt_or_ge b 53038920 with h20 | h20
        · rcases Nat.lt_or_ge b 53038900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1945 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1946 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1947 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53038980 with h23 | h23
        · rcases Nat.lt_or_ge b 53038960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1948 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1949 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1950 b hb (by omega) (by omega)
