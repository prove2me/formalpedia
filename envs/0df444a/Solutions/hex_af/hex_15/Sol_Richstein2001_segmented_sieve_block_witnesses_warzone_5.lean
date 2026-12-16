-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_5
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T16:50:03.538027+00:00
-- url     : https://prove2.me/submissions/f8154b9a-5b15-4d7b-a019-8867707c6c7d

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_92.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999125
import Theorems.hex_b8.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999126
import Theorems.hex_d0.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999127
import Theorems.hex_33.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999128
import Theorems.hex_2f.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999129
import Theorems.hex_e2.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999130
import Theorems.hex_a0.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999131
import Theorems.hex_83.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999132
import Theorems.hex_10.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999133
import Theorems.hex_33.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999134
import Theorems.hex_c5.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999135
import Theorems.hex_73.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999136
import Theorems.hex_33.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999137
import Theorems.hex_b3.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999138
import Theorems.hex_69.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999139
import Theorems.hex_66.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999140
import Theorems.hex_eb.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999141
import Theorems.hex_f3.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999142
import Theorems.hex_9b.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999143
import Theorems.hex_63.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999144
import Theorems.hex_b7.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999145
import Theorems.hex_2c.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999146
import Theorems.hex_14.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999147
import Theorems.hex_26.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999148
import Theorems.hex_db.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999149

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999125 <= b) (hhi : b < 52999150) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52999126
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999125 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999127
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999126 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999128
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999127 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999129
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999128 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999130
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999129 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999131
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999130 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999132
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999131 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999133
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999132 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999134
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999133 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999135
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999134 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999136
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999135 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999137
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999136 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999138
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999137 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999139
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999138 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999140
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999139 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999141
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999140 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999142
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999141 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999143
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999142 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999144
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999143 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999145
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999144 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999146
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999145 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999147
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999146 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999148
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999147 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999149
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999148 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999149 b hb (by omega) (by omega)
