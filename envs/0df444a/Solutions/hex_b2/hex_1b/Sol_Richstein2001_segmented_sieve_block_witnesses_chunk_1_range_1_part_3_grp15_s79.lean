-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_s79
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T06:31:47.434885+00:00
-- url     : https://prove2.me/submissions/35371f25-d2c0-4716-a4d5-3ac8fb774d11

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_3d.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1951
import Theorems.hex_54.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1952
import Theorems.hex_f3.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1953
import Theorems.hex_a4.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1954
import Theorems.hex_f3.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1955
import Theorems.hex_42.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1956
import Theorems.hex_ac.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1957
import Theorems.hex_68.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1958
import Theorems.hex_26.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1959
import Theorems.hex_60.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1960
import Theorems.hex_57.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1961
import Theorems.hex_1a.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1962
import Theorems.hex_23.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1963
import Theorems.hex_88.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1964
import Theorems.hex_76.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1965
import Theorems.hex_f6.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1966
import Theorems.hex_08.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1967
import Theorems.hex_18.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1968
import Theorems.hex_8c.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1969
import Theorems.hex_2f.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1970
import Theorems.hex_9e.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1971
import Theorems.hex_16.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1972
import Theorems.hex_c6.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1973
import Theorems.hex_85.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1974
import Theorems.hex_a5.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1975

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_s79` (blocks [52599000, 52599500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52599000 <= b) (hhi : b < 52599500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52599260 with h12 | h12
  · rcases Nat.lt_or_ge b 52599140 with h6 | h6
    · rcases Nat.lt_or_ge b 52599080 with h3 | h3
      · rcases Nat.lt_or_ge b 52599040 with h1 | h1
        · rcases Nat.lt_or_ge b 52599020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1951 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1952 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52599060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1953 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1954 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52599120 with h5 | h5
        · rcases Nat.lt_or_ge b 52599100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1955 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1956 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1957 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52599200 with h9 | h9
      · rcases Nat.lt_or_ge b 52599180 with h8 | h8
        · rcases Nat.lt_or_ge b 52599160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1958 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1959 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1960 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52599240 with h11 | h11
        · rcases Nat.lt_or_ge b 52599220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1961 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1962 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1963 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52599380 with h18 | h18
    · rcases Nat.lt_or_ge b 52599320 with h15 | h15
      · rcases Nat.lt_or_ge b 52599300 with h14 | h14
        · rcases Nat.lt_or_ge b 52599280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1964 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1965 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1966 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52599360 with h17 | h17
        · rcases Nat.lt_or_ge b 52599340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1967 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1968 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1969 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52599440 with h21 | h21
      · rcases Nat.lt_or_ge b 52599420 with h20 | h20
        · rcases Nat.lt_or_ge b 52599400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1970 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1971 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1972 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52599480 with h23 | h23
        · rcases Nat.lt_or_ge b 52599460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1973 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1974 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1975 b hb (by omega) (by omega)
