-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s77b
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-19T14:07:28.713753+00:00
-- url     : https://prove2.me/submissions/454756ae-d98e-4300-8a79-fc79a3ff8f04

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_7c.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1901
import Theorems.hex_44.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1902
import Theorems.hex_3d.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1903
import Theorems.hex_cb.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1904
import Theorems.hex_2a.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1905
import Theorems.hex_d9.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1906
import Theorems.hex_06.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1907
import Theorems.hex_60.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1908
import Theorems.hex_34.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1909
import Theorems.hex_1a.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1910
import Theorems.hex_ed.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1911
import Theorems.hex_8c.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1912
import Theorems.hex_3d.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1913
import Theorems.hex_51.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1914
import Theorems.hex_43.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1915
import Theorems.hex_68.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1916
import Theorems.hex_9e.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1917
import Theorems.hex_65.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1918
import Theorems.hex_94.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1919
import Theorems.hex_54.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1920
import Theorems.hex_e3.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1921
import Theorems.hex_58.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1922
import Theorems.hex_2d.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1923
import Theorems.hex_d2.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1924
import Theorems.hex_9e.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1925

set_option maxRecDepth 200000
theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52318000 <= b) (hhi : b < 52318500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52318020
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1901 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52318040
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1902 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52318060
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1903 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52318080
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1904 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52318100
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1905 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52318120
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1906 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52318140
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1907 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52318160
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1908 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52318180
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1909 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52318200
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1910 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52318220
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1911 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52318240
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1912 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52318260
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1913 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52318280
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1914 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52318300
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1915 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52318320
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1916 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52318340
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1917 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52318360
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1918 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52318380
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1919 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52318400
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1920 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52318420
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1921 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52318440
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1922 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52318460
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1923 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52318480
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1924 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1925 b hb (by omega) (by omega)
