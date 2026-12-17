-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_s40
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-17T16:40:47.279136+00:00
-- url     : https://prove2.me/submissions/fa91520f-a0e2-4ea0-b976-f30f6729767c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_eb.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0976
import Theorems.hex_b2.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0977
import Theorems.hex_b3.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0978
import Theorems.hex_ff.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0979
import Theorems.hex_5f.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0980
import Theorems.hex_a6.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0981
import Theorems.hex_04.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0982
import Theorems.hex_8c.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0983
import Theorems.hex_12.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0984
import Theorems.hex_25.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1226
import Theorems.hex_c6.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1227
import Theorems.hex_0b.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1228
import Theorems.hex_48.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1229
import Theorems.hex_81.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1230
import Theorems.hex_ad.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1231
import Theorems.hex_62.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1232
import Theorems.hex_81.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1233
import Theorems.hex_cc.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1234
import Theorems.hex_77.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1235
import Theorems.hex_0f.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1236
import Theorems.hex_7f.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1237
import Theorems.hex_d0.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1238
import Theorems.hex_d5.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1239
import Theorems.hex_0c.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1240
import Theorems.hex_f8.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1241

set_option maxRecDepth 200000
theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52899500 <= b) (hhi : b < 52900000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52899520
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0976 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52899540
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0977 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52899560
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0978 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52899580
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0979 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52899600
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0980 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52899620
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0981 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52899640
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0982 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52899660
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0983 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52899680
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0984 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52899700
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1226 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52899720
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1227 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52899740
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1228 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52899760
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1229 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52899780
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1230 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52899800
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1231 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52899820
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1232 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52899840
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1233 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52899860
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1234 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52899880
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1235 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52899900
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1236 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52899920
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1237 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52899940
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1238 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52899960
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1239 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52899980
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1240 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1241 b hb (by omega) (by omega)
