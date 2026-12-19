-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_s05b
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-18T18:25:39.829176+00:00
-- url     : https://prove2.me/submissions/d4f29cb1-3055-4605-aec4-029d8d9d0da4

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_4a.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0101b
import Theorems.hex_45.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0102b
import Theorems.hex_90.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0103b
import Theorems.hex_0f.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0104b
import Theorems.hex_84.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0105b
import Theorems.hex_9d.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0106b
import Theorems.hex_45.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0107b
import Theorems.hex_ff.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0108b
import Theorems.hex_e2.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0109b
import Theorems.hex_43.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0110b
import Theorems.hex_58.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0111b
import Theorems.hex_80.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0112b
import Theorems.hex_28.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0113b
import Theorems.hex_7b.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0114b
import Theorems.hex_4f.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0115b
import Theorems.hex_19.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0116b
import Theorems.hex_4c.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0117b
import Theorems.hex_1c.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0118b
import Theorems.hex_f1.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0119b
import Theorems.hex_6b.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0120b
import Theorems.hex_70.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0121b
import Theorems.hex_9c.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0122b
import Theorems.hex_b5.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0123b
import Theorems.hex_f6.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0124b
import Theorems.hex_fd.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0125b

set_option maxRecDepth 200000
theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52522000 <= b) (hhi : b < 52522500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52522020
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0101b b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52522040
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0102b b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52522060
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0103b b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52522080
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0104b b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52522100
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0105b b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52522120
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0106b b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52522140
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0107b b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52522160
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0108b b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52522180
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0109b b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52522200
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0110b b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52522220
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0111b b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52522240
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0112b b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52522260
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0113b b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52522280
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0114b b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52522300
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0115b b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52522320
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0116b b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52522340
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0117b b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52522360
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0118b b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52522380
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0119b b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52522400
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0120b b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52522420
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0121b b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52522440
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0122b b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52522460
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0123b b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52522480
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0124b b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k0125b b hb (by omega) (by omega)
