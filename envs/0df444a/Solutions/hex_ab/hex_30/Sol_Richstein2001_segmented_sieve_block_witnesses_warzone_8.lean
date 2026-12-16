-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_8
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:23:30.989375+00:00
-- url     : https://prove2.me/submissions/d06dec48-f07f-42f9-8be7-7ea5df04c83b

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_ec.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999200
import Theorems.hex_56.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999201
import Theorems.hex_74.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999202
import Theorems.hex_9a.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999203
import Theorems.hex_97.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999204
import Theorems.hex_41.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999205
import Theorems.hex_21.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999206
import Theorems.hex_4c.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999207
import Theorems.hex_24.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999208
import Theorems.hex_c9.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999209
import Theorems.hex_a2.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999210
import Theorems.hex_bc.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999211
import Theorems.hex_d6.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999212
import Theorems.hex_d2.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999213
import Theorems.hex_29.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999214
import Theorems.hex_15.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999215
import Theorems.hex_9f.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999216
import Theorems.hex_b1.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999217
import Theorems.hex_9b.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999218
import Theorems.hex_37.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999219
import Theorems.hex_e6.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999220
import Theorems.hex_3a.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999221
import Theorems.hex_9b.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999222
import Theorems.hex_06.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999223
import Theorems.hex_7a.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999224

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999200 <= b) (hhi : b < 52999225) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52999201
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999200 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999202
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999201 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999203
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999202 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999204
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999203 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999205
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999204 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999206
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999205 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999207
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999206 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999208
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999207 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999209
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999208 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999210
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999209 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999211
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999210 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999212
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999211 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999213
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999212 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999214
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999213 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999215
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999214 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999216
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999215 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999217
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999216 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999218
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999217 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999219
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999218 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999220
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999219 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999221
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999220 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999222
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999221 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999223
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999222 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999224
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999223 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999224 b hb (by omega) (by omega)
