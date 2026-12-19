-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_s07b
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-18T19:20:12.681379+00:00
-- url     : https://prove2.me/submissions/2b8a1c29-d983-441b-9f88-d8d8c24fee48

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_bb.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0151b
import Theorems.hex_5c.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0152b
import Theorems.hex_ed.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0153b
import Theorems.hex_f9.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0154b
import Theorems.hex_64.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0155b
import Theorems.hex_b8.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0156b
import Theorems.hex_23.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0157b
import Theorems.hex_18.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0158b
import Theorems.hex_42.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0159b
import Theorems.hex_15.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0160b
import Theorems.hex_e7.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0161b
import Theorems.hex_34.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0162b
import Theorems.hex_37.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0163b
import Theorems.hex_8c.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0164b
import Theorems.hex_ee.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0165b
import Theorems.hex_62.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0166b
import Theorems.hex_14.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0167b
import Theorems.hex_97.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0168b
import Theorems.hex_c9.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0169b
import Theorems.hex_df.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0170b
import Theorems.hex_ff.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0171b
import Theorems.hex_25.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0172b
import Theorems.hex_49.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0173b
import Theorems.hex_5a.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0174b
import Theorems.hex_f2.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0175b

set_option maxRecDepth 200000
theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52523000 <= b) (hhi : b < 52523500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52523020
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0151b b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52523040
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0152b b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52523060
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0153b b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52523080
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0154b b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52523100
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0155b b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52523120
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0156b b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52523140
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0157b b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52523160
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0158b b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52523180
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0159b b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52523200
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0160b b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52523220
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0161b b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52523240
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0162b b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52523260
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0163b b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52523280
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0164b b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52523300
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0165b b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52523320
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0166b b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52523340
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0167b b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52523360
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0168b b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52523380
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0169b b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52523400
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0170b b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52523420
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0171b b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52523440
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0172b b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52523460
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0173b b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52523480
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0174b b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0175b b hb (by omega) (by omega)
