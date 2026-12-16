-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_10
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:29:12.037755+00:00
-- url     : https://prove2.me/submissions/8f72f8af-989f-451a-9d9a-0a8474ab6c95

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_94.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999250
import Theorems.hex_4f.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999251
import Theorems.hex_87.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999252
import Theorems.hex_77.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999253
import Theorems.hex_0c.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999254
import Theorems.hex_bc.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999255
import Theorems.hex_0c.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999256
import Theorems.hex_18.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999257
import Theorems.hex_15.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999258
import Theorems.hex_58.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999259
import Theorems.hex_1e.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999260
import Theorems.hex_45.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999261
import Theorems.hex_18.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999262
import Theorems.hex_6a.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999263
import Theorems.hex_04.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999264
import Theorems.hex_12.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999265
import Theorems.hex_77.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999266
import Theorems.hex_8b.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999267
import Theorems.hex_c9.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999268
import Theorems.hex_c4.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999269
import Theorems.hex_83.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999270
import Theorems.hex_d4.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999271
import Theorems.hex_f7.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999272
import Theorems.hex_30.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999273
import Theorems.hex_38.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999274

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999250 <= b) (hhi : b < 52999275) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52999251
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999250 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999252
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999251 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999253
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999252 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999254
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999253 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999255
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999254 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999256
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999255 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999257
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999256 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999258
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999257 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999259
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999258 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999260
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999259 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999261
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999260 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999262
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999261 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999263
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999262 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999264
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999263 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999265
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999264 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999266
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999265 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999267
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999266 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999268
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999267 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999269
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999268 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999270
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999269 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999271
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999270 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999272
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999271 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999273
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999272 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999274
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999273 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999274 b hb (by omega) (by omega)
