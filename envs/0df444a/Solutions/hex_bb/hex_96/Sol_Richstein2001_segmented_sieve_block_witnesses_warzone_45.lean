-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_45
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:41:19.780619+00:00
-- url     : https://prove2.me/submissions/abd604b9-b36d-45f1-b905-e13f5269b432

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_69.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_45_b52065125
import Theorems.hex_e3.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_45_b52065126
import Theorems.hex_f7.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_45_b52065127
import Theorems.hex_9a.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_45_b52065128
import Theorems.hex_b4.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_45_b52065129
import Theorems.hex_c5.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_45_b52065130
import Theorems.hex_20.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_45_b52065131
import Theorems.hex_64.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_45_b52065132
import Theorems.hex_3c.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_45_b52065133
import Theorems.hex_fe.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_45_b52065134
import Theorems.hex_fe.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_45_b52065135
import Theorems.hex_33.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_45_b52065136
import Theorems.hex_67.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_45_b52065137
import Theorems.hex_c2.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_45_b52065138
import Theorems.hex_d9.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_45_b52065139
import Theorems.hex_11.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_45_b52065140
import Theorems.hex_8d.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_45_b52065141
import Theorems.hex_34.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_45_b52065142
import Theorems.hex_76.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_45_b52065143
import Theorems.hex_9d.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_45_b52065144
import Theorems.hex_f4.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_45_b52065145
import Theorems.hex_4c.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_45_b52065146
import Theorems.hex_9d.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_45_b52065147
import Theorems.hex_f6.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_45_b52065148
import Theorems.hex_97.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_45_b52065149

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52065125 <= b) (hhi : b < 52065150) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52065126
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065125 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52065127
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065126 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52065128
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065127 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52065129
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065128 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52065130
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065129 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52065131
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065130 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52065132
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065131 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52065133
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065132 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52065134
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065133 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52065135
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065134 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52065136
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065135 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52065137
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065136 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52065138
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065137 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52065139
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065138 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52065140
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065139 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52065141
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065140 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52065142
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065141 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52065143
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065142 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52065144
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065143 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52065145
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065144 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52065146
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065145 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52065147
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065146 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52065148
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065147 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52065149
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065148 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065149 b hb (by omega) (by omega)
