-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_49
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:56:48.606857+00:00
-- url     : https://prove2.me/submissions/c77a3201-82ef-495b-bffd-b45e87165ab1

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_f4.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_49_b52065225
import Theorems.hex_68.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_49_b52065226
import Theorems.hex_fe.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_49_b52065227
import Theorems.hex_c5.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_49_b52065228
import Theorems.hex_86.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_49_b52065229
import Theorems.hex_c6.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_49_b52065230
import Theorems.hex_d7.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_49_b52065231
import Theorems.hex_2b.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_49_b52065232
import Theorems.hex_fd.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_49_b52065233
import Theorems.hex_58.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_49_b52065234
import Theorems.hex_67.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_49_b52065235
import Theorems.hex_9e.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_49_b52065236
import Theorems.hex_fd.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_49_b52065237
import Theorems.hex_b9.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_49_b52065238
import Theorems.hex_88.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_49_b52065239
import Theorems.hex_fb.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_49_b52065240
import Theorems.hex_ff.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_49_b52065241
import Theorems.hex_39.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_49_b52065242
import Theorems.hex_6e.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_49_b52065243
import Theorems.hex_9f.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_49_b52065244
import Theorems.hex_9d.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_49_b52065245
import Theorems.hex_4f.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_49_b52065246
import Theorems.hex_33.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_49_b52065247
import Theorems.hex_ac.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_49_b52065248
import Theorems.hex_ab.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_49_b52065249

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52065225 <= b) (hhi : b < 52065250) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52065226
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065225 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52065227
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065226 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52065228
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065227 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52065229
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065228 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52065230
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065229 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52065231
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065230 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52065232
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065231 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52065233
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065232 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52065234
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065233 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52065235
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065234 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52065236
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065235 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52065237
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065236 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52065238
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065237 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52065239
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065238 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52065240
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065239 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52065241
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065240 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52065242
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065241 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52065243
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065242 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52065244
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065243 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52065245
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065244 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52065246
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065245 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52065247
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065246 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52065248
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065247 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52065249
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065248 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065249 b hb (by omega) (by omega)
