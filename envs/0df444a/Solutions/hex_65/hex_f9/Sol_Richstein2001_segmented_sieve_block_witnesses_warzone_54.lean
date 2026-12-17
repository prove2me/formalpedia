-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_54
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:09:01.618353+00:00
-- url     : https://prove2.me/submissions/426890c4-bba7-4fd0-8e0b-4c10b70f198d

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_16.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_54_b52065350
import Theorems.hex_1c.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_54_b52065351
import Theorems.hex_18.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_54_b52065352
import Theorems.hex_2e.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_54_b52065353
import Theorems.hex_87.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_54_b52065354
import Theorems.hex_59.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_54_b52065355
import Theorems.hex_8f.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_54_b52065356
import Theorems.hex_3b.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_54_b52065357
import Theorems.hex_aa.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_54_b52065358
import Theorems.hex_bc.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_54_b52065359
import Theorems.hex_e2.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_54_b52065360
import Theorems.hex_39.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_54_b52065361
import Theorems.hex_1e.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_54_b52065362
import Theorems.hex_cd.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_54_b52065363
import Theorems.hex_9a.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_54_b52065364
import Theorems.hex_8b.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_54_b52065365
import Theorems.hex_29.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_54_b52065366
import Theorems.hex_d4.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_54_b52065367
import Theorems.hex_63.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_54_b52065368
import Theorems.hex_11.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_54_b52065369
import Theorems.hex_eb.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_54_b52065370
import Theorems.hex_48.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_54_b52065371
import Theorems.hex_5c.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_54_b52065372
import Theorems.hex_9e.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_54_b52065373
import Theorems.hex_61.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_54_b52065374

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52065350 <= b) (hhi : b < 52065375) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52065351
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065350 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52065352
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065351 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52065353
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065352 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52065354
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065353 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52065355
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065354 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52065356
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065355 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52065357
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065356 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52065358
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065357 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52065359
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065358 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52065360
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065359 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52065361
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065360 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52065362
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065361 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52065363
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065362 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52065364
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065363 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52065365
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065364 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52065366
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065365 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52065367
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065366 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52065368
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065367 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52065369
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065368 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52065370
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065369 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52065371
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065370 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52065372
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065371 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52065373
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065372 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52065374
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065373 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065374 b hb (by omega) (by omega)
