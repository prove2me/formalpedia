-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_18
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:09:12.18801+00:00
-- url     : https://prove2.me/submissions/67244665-cbed-401e-ba67-b127f2e6aa1c

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_d5.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999450
import Theorems.hex_82.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999451
import Theorems.hex_87.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999452
import Theorems.hex_6c.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999453
import Theorems.hex_80.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999454
import Theorems.hex_11.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999455
import Theorems.hex_e4.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999456
import Theorems.hex_37.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999457
import Theorems.hex_23.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999458
import Theorems.hex_22.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999459
import Theorems.hex_43.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999460
import Theorems.hex_ea.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999461
import Theorems.hex_31.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999462
import Theorems.hex_5f.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999463
import Theorems.hex_4c.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999464
import Theorems.hex_bf.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999465
import Theorems.hex_61.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999466
import Theorems.hex_4c.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999467
import Theorems.hex_fb.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999468
import Theorems.hex_d7.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999469
import Theorems.hex_40.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999470
import Theorems.hex_49.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999471
import Theorems.hex_f0.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999472
import Theorems.hex_4d.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999473
import Theorems.hex_94.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999474

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999450 <= b) (hhi : b < 52999475) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52999451
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999450 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999452
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999451 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999453
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999452 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999454
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999453 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999455
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999454 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999456
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999455 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999457
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999456 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999458
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999457 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999459
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999458 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999460
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999459 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999461
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999460 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999462
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999461 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999463
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999462 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999464
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999463 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999465
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999464 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999466
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999465 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999467
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999466 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999468
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999467 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999469
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999468 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999470
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999469 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999471
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999470 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999472
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999471 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999473
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999472 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999474
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999473 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999474 b hb (by omega) (by omega)
