-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_s77b
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-19T02:54:16.925152+00:00
-- url     : https://prove2.me/submissions/edc26d45-bc24-41a4-bbb2-38dbc79c6c8b

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_92.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1901b
import Theorems.hex_58.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1902b
import Theorems.hex_66.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1903b
import Theorems.hex_45.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1904b
import Theorems.hex_e8.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1905b
import Theorems.hex_45.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1906b
import Theorems.hex_8b.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1907b
import Theorems.hex_64.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1908b
import Theorems.hex_dc.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1909b
import Theorems.hex_e7.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1910b
import Theorems.hex_30.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1911b
import Theorems.hex_26.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1912b
import Theorems.hex_52.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1913b
import Theorems.hex_f6.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1914b
import Theorems.hex_73.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1915b
import Theorems.hex_e4.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1916b
import Theorems.hex_f7.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1917b
import Theorems.hex_5b.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1918b
import Theorems.hex_9d.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1919b
import Theorems.hex_16.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1920b
import Theorems.hex_00.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1921b
import Theorems.hex_64.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1922b
import Theorems.hex_20.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1923b
import Theorems.hex_f1.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1924b
import Theorems.hex_6d.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1925b

set_option maxRecDepth 200000
theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52158000 <= b) (hhi : b < 52158500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52158020
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1901b b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52158040
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1902b b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52158060
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1903b b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52158080
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1904b b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52158100
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1905b b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52158120
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1906b b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52158140
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1907b b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52158160
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1908b b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52158180
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1909b b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52158200
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1910b b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52158220
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1911b b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52158240
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1912b b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52158260
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1913b b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52158280
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1914b b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52158300
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1915b b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52158320
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1916b b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52158340
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1917b b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52158360
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1918b b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52158380
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1919b b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52158400
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1920b b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52158420
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1921b b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52158440
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1922b b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52158460
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1923b b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52158480
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1924b b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1925b b hb (by omega) (by omega)
