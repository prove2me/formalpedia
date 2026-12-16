-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_14
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:53:43.628172+00:00
-- url     : https://prove2.me/submissions/747125bb-9314-44eb-8329-bc8bad386c6d

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_df.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999350
import Theorems.hex_3d.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999351
import Theorems.hex_6c.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999352
import Theorems.hex_45.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999353
import Theorems.hex_f3.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999354
import Theorems.hex_39.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999355
import Theorems.hex_c7.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999356
import Theorems.hex_76.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999357
import Theorems.hex_57.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999358
import Theorems.hex_93.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999359
import Theorems.hex_47.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999360
import Theorems.hex_95.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999361
import Theorems.hex_ad.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999362
import Theorems.hex_89.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999363
import Theorems.hex_7f.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999364
import Theorems.hex_12.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999365
import Theorems.hex_ce.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999366
import Theorems.hex_5c.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999367
import Theorems.hex_0e.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999368
import Theorems.hex_25.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999369
import Theorems.hex_ec.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999370
import Theorems.hex_21.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999371
import Theorems.hex_a4.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999372
import Theorems.hex_11.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999373
import Theorems.hex_bd.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999374

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999350 <= b) (hhi : b < 52999375) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52999351
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999350 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999352
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999351 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999353
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999352 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999354
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999353 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999355
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999354 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999356
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999355 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999357
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999356 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999358
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999357 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999359
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999358 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999360
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999359 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999361
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999360 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999362
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999361 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999363
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999362 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999364
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999363 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999365
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999364 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999366
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999365 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999367
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999366 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999368
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999367 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999369
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999368 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999370
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999369 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999371
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999370 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999372
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999371 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999373
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999372 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999374
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999373 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999374 b hb (by omega) (by omega)
