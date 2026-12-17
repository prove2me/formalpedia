-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_56
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:16:51.524345+00:00
-- url     : https://prove2.me/submissions/e7d21899-f9d9-4c14-b198-fd0e0786b223

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_7c.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_56_b52065400
import Theorems.hex_b9.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_56_b52065401
import Theorems.hex_71.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_56_b52065402
import Theorems.hex_67.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_56_b52065403
import Theorems.hex_53.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_56_b52065404
import Theorems.hex_6e.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_56_b52065405
import Theorems.hex_20.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_56_b52065406
import Theorems.hex_8e.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_56_b52065407
import Theorems.hex_48.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_56_b52065408
import Theorems.hex_6e.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_56_b52065409
import Theorems.hex_13.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_56_b52065410
import Theorems.hex_de.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_56_b52065411
import Theorems.hex_1f.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_56_b52065412
import Theorems.hex_78.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_56_b52065413
import Theorems.hex_04.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_56_b52065414
import Theorems.hex_60.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_56_b52065415
import Theorems.hex_36.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_56_b52065416
import Theorems.hex_e7.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_56_b52065417
import Theorems.hex_c1.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_56_b52065418
import Theorems.hex_92.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_56_b52065419
import Theorems.hex_5d.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_56_b52065420
import Theorems.hex_32.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_56_b52065421
import Theorems.hex_ae.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_56_b52065422
import Theorems.hex_19.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_56_b52065423
import Theorems.hex_7f.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_56_b52065424

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52065400 <= b) (hhi : b < 52065425) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52065401
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065400 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52065402
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065401 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52065403
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065402 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52065404
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065403 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52065405
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065404 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52065406
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065405 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52065407
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065406 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52065408
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065407 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52065409
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065408 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52065410
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065409 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52065411
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065410 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52065412
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065411 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52065413
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065412 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52065414
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065413 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52065415
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065414 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52065416
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065415 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52065417
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065416 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52065418
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065417 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52065419
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065418 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52065420
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065419 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52065421
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065420 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52065422
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065421 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52065423
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065422 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52065424
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065423 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065424 b hb (by omega) (by omega)
