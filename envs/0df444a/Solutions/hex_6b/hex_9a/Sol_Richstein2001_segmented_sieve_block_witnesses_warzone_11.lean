-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_11
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:27:39.049163+00:00
-- url     : https://prove2.me/submissions/5e472689-b51a-4045-ac7a-3076ca75e9ce

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_7c.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999275
import Theorems.hex_aa.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999276
import Theorems.hex_af.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999277
import Theorems.hex_21.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999278
import Theorems.hex_72.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999279
import Theorems.hex_6d.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999280
import Theorems.hex_40.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999281
import Theorems.hex_ab.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999282
import Theorems.hex_1e.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999283
import Theorems.hex_ae.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999284
import Theorems.hex_1f.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999285
import Theorems.hex_b4.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999286
import Theorems.hex_7a.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999287
import Theorems.hex_7f.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999288
import Theorems.hex_ee.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999289
import Theorems.hex_30.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999290
import Theorems.hex_e6.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999291
import Theorems.hex_7b.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999292
import Theorems.hex_a7.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999293
import Theorems.hex_ab.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999294
import Theorems.hex_5b.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999295
import Theorems.hex_f2.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999296
import Theorems.hex_f7.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999297
import Theorems.hex_8d.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999298
import Theorems.hex_0d.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999299

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999275 <= b) (hhi : b < 52999300) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52999276
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999275 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999277
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999276 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999278
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999277 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999279
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999278 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999280
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999279 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999281
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999280 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999282
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999281 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999283
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999282 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999284
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999283 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999285
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999284 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999286
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999285 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999287
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999286 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999288
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999287 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999289
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999288 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999290
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999289 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999291
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999290 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999292
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999291 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999293
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999292 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999294
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999293 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999295
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999294 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999296
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999295 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999297
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999296 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999298
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999297 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999299
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999298 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999299 b hb (by omega) (by omega)
