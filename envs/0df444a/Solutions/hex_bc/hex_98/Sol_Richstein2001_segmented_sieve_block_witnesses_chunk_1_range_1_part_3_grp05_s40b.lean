-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s40b
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-19T07:10:02.298368+00:00
-- url     : https://prove2.me/submissions/78f0106a-b0e6-42a1-bdbc-4f81e6900720

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_c8.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0976b
import Theorems.hex_86.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0977b
import Theorems.hex_05.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0978b
import Theorems.hex_7d.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0979b
import Theorems.hex_01.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0980b
import Theorems.hex_1a.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0981b
import Theorems.hex_a3.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0982b
import Theorems.hex_93.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0983b
import Theorems.hex_3e.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0984b
import Theorems.hex_4c.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0985b
import Theorems.hex_87.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0986b
import Theorems.hex_6e.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0987b
import Theorems.hex_cf.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0988b
import Theorems.hex_0f.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0989b
import Theorems.hex_75.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0990b
import Theorems.hex_4e.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0991b
import Theorems.hex_91.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0992b
import Theorems.hex_8d.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0993b
import Theorems.hex_2b.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0994b
import Theorems.hex_50.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0995b
import Theorems.hex_80.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0996b
import Theorems.hex_b1.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0997b
import Theorems.hex_6a.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0998b
import Theorems.hex_a8.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0999b
import Theorems.hex_68.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1000b

set_option maxRecDepth 200000
theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52179500 <= b) (hhi : b < 52180000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52179520
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0976b b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52179540
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0977b b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52179560
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0978b b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52179580
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0979b b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52179600
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0980b b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52179620
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0981b b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52179640
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0982b b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52179660
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0983b b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52179680
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0984b b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52179700
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0985b b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52179720
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0986b b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52179740
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0987b b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52179760
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0988b b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52179780
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0989b b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52179800
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0990b b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52179820
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0991b b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52179840
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0992b b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52179860
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0993b b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52179880
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0994b b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52179900
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0995b b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52179920
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0996b b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52179940
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0997b b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52179960
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0998b b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52179980
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k0999b b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1000b b hb (by omega) (by omega)
