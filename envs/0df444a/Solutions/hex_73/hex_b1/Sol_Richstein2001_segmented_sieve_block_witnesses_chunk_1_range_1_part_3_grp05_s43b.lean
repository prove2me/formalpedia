-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s43b
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-19T09:55:46.624119+00:00
-- url     : https://prove2.me/submissions/56a5a3e5-2c4a-4b03-b507-d7f1d1a793b1

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_04.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1051b
import Theorems.hex_a1.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1052b
import Theorems.hex_b7.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1053b
import Theorems.hex_5c.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1054b
import Theorems.hex_ff.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1055b
import Theorems.hex_7c.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1056b
import Theorems.hex_bc.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1057b
import Theorems.hex_d2.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1058b
import Theorems.hex_aa.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1059b
import Theorems.hex_ef.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1060b
import Theorems.hex_b0.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1061b
import Theorems.hex_fb.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1062b
import Theorems.hex_89.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1063b
import Theorems.hex_a8.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1064b
import Theorems.hex_b6.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1065b
import Theorems.hex_7e.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1066b_h1
import Theorems.hex_f1.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1066b_h2
import Theorems.hex_9c.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1067b
import Theorems.hex_72.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1068b
import Theorems.hex_de.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1069b
import Theorems.hex_07.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1070b
import Theorems.hex_c4.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1071b
import Theorems.hex_24.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1072b
import Theorems.hex_c4.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1073b
import Theorems.hex_d7.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1074b
import Theorems.hex_39.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1075b

set_option maxRecDepth 200000
theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52181000 <= b) (hhi : b < 52181500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52181020
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1051b b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52181040
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1052b b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52181060
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1053b b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52181080
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1054b b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52181100
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1055b b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52181120
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1056b b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52181140
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1057b b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52181160
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1058b b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52181180
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1059b b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52181200
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1060b b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52181220
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1061b b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52181240
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1062b b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52181260
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1063b b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52181280
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1064b b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52181300
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1065b b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52181310
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1066b_h1 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52181320
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1066b_h2 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52181340
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1067b b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52181360
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1068b b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52181380
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1069b b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52181400
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1070b b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52181420
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1071b b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52181440
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1072b b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52181460
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1073b b hb (by omega) hk23
                                                ·
                                                  by_cases hk24 : b < 52181480
                                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1074b b hb (by omega) hk24
                                                  ·
                                                    exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1075b b hb (by omega) (by omega)
