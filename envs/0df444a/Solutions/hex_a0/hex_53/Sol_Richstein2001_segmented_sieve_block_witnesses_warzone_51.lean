-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_51
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:56:55.793868+00:00
-- url     : https://prove2.me/submissions/444a21d8-0ce4-457b-929e-ec2b0851e9a1

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_de.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_51_b52065275
import Theorems.hex_2e.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_51_b52065276
import Theorems.hex_49.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_51_b52065277
import Theorems.hex_5f.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_51_b52065278
import Theorems.hex_71.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_51_b52065279
import Theorems.hex_cc.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_51_b52065280
import Theorems.hex_4f.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_51_b52065281
import Theorems.hex_ec.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_51_b52065282
import Theorems.hex_e7.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_51_b52065283
import Theorems.hex_04.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_51_b52065284
import Theorems.hex_72.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_51_b52065285
import Theorems.hex_e5.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_51_b52065286
import Theorems.hex_2a.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_51_b52065287
import Theorems.hex_ca.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_51_b52065288
import Theorems.hex_2e.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_51_b52065289
import Theorems.hex_01.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_51_b52065290
import Theorems.hex_7d.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_51_b52065291
import Theorems.hex_be.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_51_b52065292
import Theorems.hex_7b.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_51_b52065293
import Theorems.hex_20.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_51_b52065294
import Theorems.hex_2a.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_51_b52065295
import Theorems.hex_27.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_51_b52065296
import Theorems.hex_2e.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_51_b52065297
import Theorems.hex_45.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_51_b52065298
import Theorems.hex_be.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_51_b52065299

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52065275 <= b) (hhi : b < 52065300) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52065276
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065275 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52065277
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065276 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52065278
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065277 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52065279
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065278 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52065280
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065279 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52065281
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065280 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52065282
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065281 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52065283
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065282 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52065284
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065283 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52065285
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065284 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52065286
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065285 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52065287
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065286 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52065288
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065287 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52065289
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065288 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52065290
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065289 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52065291
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065290 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52065292
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065291 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52065293
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065292 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52065294
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065293 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52065295
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065294 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52065296
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065295 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52065297
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065296 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52065298
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065297 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52065299
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065298 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065299 b hb (by omega) (by omega)
