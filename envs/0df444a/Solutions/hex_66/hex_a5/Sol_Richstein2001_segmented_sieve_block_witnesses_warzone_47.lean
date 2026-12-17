-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_47
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:48:03.911584+00:00
-- url     : https://prove2.me/submissions/d71258cf-358d-4bcd-ba80-9a679d1049b1

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_85.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_47_b52065175
import Theorems.hex_7c.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_47_b52065176
import Theorems.hex_dc.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_47_b52065177
import Theorems.hex_f5.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_47_b52065178
import Theorems.hex_fd.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_47_b52065179
import Theorems.hex_ce.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_47_b52065180
import Theorems.hex_67.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_47_b52065181
import Theorems.hex_e2.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_47_b52065182
import Theorems.hex_37.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_47_b52065183
import Theorems.hex_a0.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_47_b52065184
import Theorems.hex_5d.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_47_b52065185
import Theorems.hex_14.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_47_b52065186
import Theorems.hex_5e.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_47_b52065187
import Theorems.hex_20.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_47_b52065188
import Theorems.hex_f4.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_47_b52065189
import Theorems.hex_f9.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_47_b52065190
import Theorems.hex_7d.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_47_b52065191
import Theorems.hex_5a.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_47_b52065192
import Theorems.hex_8c.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_47_b52065193
import Theorems.hex_bb.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_47_b52065194
import Theorems.hex_64.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_47_b52065195
import Theorems.hex_96.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_47_b52065196
import Theorems.hex_f2.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_47_b52065197
import Theorems.hex_b0.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_47_b52065198
import Theorems.hex_38.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_47_b52065199

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52065175 <= b) (hhi : b < 52065200) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52065176
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065175 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52065177
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065176 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52065178
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065177 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52065179
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065178 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52065180
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065179 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52065181
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065180 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52065182
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065181 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52065183
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065182 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52065184
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065183 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52065185
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065184 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52065186
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065185 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52065187
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065186 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52065188
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065187 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52065189
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065188 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52065190
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065189 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52065191
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065190 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52065192
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065191 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52065193
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065192 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52065194
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065193 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52065195
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065194 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52065196
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065195 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52065197
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065196 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52065198
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065197 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52065199
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065198 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065199 b hb (by omega) (by omega)
