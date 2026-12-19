-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_s79
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-19T12:37:34.326536+00:00
-- url     : https://prove2.me/submissions/583c1b4e-eb1c-47f8-81e6-6a1bac57f07d

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_9b.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1951
import Theorems.hex_8d.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1952
import Theorems.hex_17.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1953
import Theorems.hex_f8.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1954
import Theorems.hex_e7.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1955
import Theorems.hex_14.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1956
import Theorems.hex_68.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1957
import Theorems.hex_69.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1958
import Theorems.hex_bf.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1959
import Theorems.hex_dc.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1960
import Theorems.hex_49.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1961
import Theorems.hex_5f.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1962
import Theorems.hex_1f.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1963
import Theorems.hex_d6.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1964
import Theorems.hex_ee.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1965
import Theorems.hex_97.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1966
import Theorems.hex_05.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1967
import Theorems.hex_e6.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1968
import Theorems.hex_3e.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1969
import Theorems.hex_2f.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1970
import Theorems.hex_25.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1971
import Theorems.hex_ba.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1972
import Theorems.hex_9c.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1973
import Theorems.hex_1f.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1974
import Theorems.hex_6b.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1975

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_s79` (blocks [52279000, 52279500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52279000 <= b) (hhi : b < 52279500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52279260 with h12 | h12
  · rcases Nat.lt_or_ge b 52279140 with h6 | h6
    · rcases Nat.lt_or_ge b 52279080 with h3 | h3
      · rcases Nat.lt_or_ge b 52279040 with h1 | h1
        · rcases Nat.lt_or_ge b 52279020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1951 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1952 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52279060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1953 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1954 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52279120 with h5 | h5
        · rcases Nat.lt_or_ge b 52279100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1955 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1956 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1957 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52279200 with h9 | h9
      · rcases Nat.lt_or_ge b 52279180 with h8 | h8
        · rcases Nat.lt_or_ge b 52279160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1958 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1959 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1960 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52279240 with h11 | h11
        · rcases Nat.lt_or_ge b 52279220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1961 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1962 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1963 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52279380 with h18 | h18
    · rcases Nat.lt_or_ge b 52279320 with h15 | h15
      · rcases Nat.lt_or_ge b 52279300 with h14 | h14
        · rcases Nat.lt_or_ge b 52279280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1964 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1965 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1966 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52279360 with h17 | h17
        · rcases Nat.lt_or_ge b 52279340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1967 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1968 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1969 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52279440 with h21 | h21
      · rcases Nat.lt_or_ge b 52279420 with h20 | h20
        · rcases Nat.lt_or_ge b 52279400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1970 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1971 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1972 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52279480 with h23 | h23
        · rcases Nat.lt_or_ge b 52279460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1973 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1974 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp07_k1975 b hb (by omega) (by omega)
