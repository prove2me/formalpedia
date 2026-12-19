-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_s40b
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-18T23:30:38.255747+00:00
-- url     : https://prove2.me/submissions/8ebda0c6-1b0f-4057-a7ad-c6766a454fa4

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_60.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0976b
import Theorems.hex_ec.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0977b
import Theorems.hex_14.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0978b
import Theorems.hex_35.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0979b
import Theorems.hex_a0.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0980b
import Theorems.hex_88.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0981b
import Theorems.hex_9a.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0982b
import Theorems.hex_0e.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0983b
import Theorems.hex_52.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0984b
import Theorems.hex_d9.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0985b
import Theorems.hex_bd.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0986b
import Theorems.hex_7e.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0987b
import Theorems.hex_24.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0988b
import Theorems.hex_e7.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0989b
import Theorems.hex_55.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0990b
import Theorems.hex_d8.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0991b
import Theorems.hex_a8.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0992b
import Theorems.hex_06.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0993b
import Theorems.hex_38.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0994b
import Theorems.hex_62.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0995b
import Theorems.hex_54.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0996b
import Theorems.hex_8c.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0997b
import Theorems.hex_ba.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0998b
import Theorems.hex_f1.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0999b
import Theorems.hex_59.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1000b

set_option maxRecDepth 200000
theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52139500 <= b) (hhi : b < 52140000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52139520
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0976b b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52139540
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0977b b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52139560
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0978b b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52139580
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0979b b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52139600
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0980b b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52139620
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0981b b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52139640
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0982b b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52139660
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0983b b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52139680
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0984b b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52139700
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0985b b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52139720
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0986b b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52139740
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0987b b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52139760
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0988b b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52139780
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0989b b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52139800
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0990b b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52139820
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0991b b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52139840
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0992b b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52139860
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0993b b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52139880
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0994b b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52139900
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0995b b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52139920
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0996b b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52139940
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0997b b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52139960
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0998b b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52139980
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0999b b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1000b b hb (by omega) (by omega)
