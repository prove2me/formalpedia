-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_s08b
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-18T19:37:18.685302+00:00
-- url     : https://prove2.me/submissions/ff37560d-9e5e-4df5-8802-e3adcdc05a92

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_97.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0176b
import Theorems.hex_3a.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0177b
import Theorems.hex_8c.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0178b
import Theorems.hex_1a.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0179b
import Theorems.hex_07.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0180b
import Theorems.hex_3a.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0181b
import Theorems.hex_ba.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0182b
import Theorems.hex_50.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0183b
import Theorems.hex_bb.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0184b
import Theorems.hex_ea.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0185b
import Theorems.hex_07.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0186b
import Theorems.hex_2b.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0187b
import Theorems.hex_c9.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0188b
import Theorems.hex_64.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0189b
import Theorems.hex_96.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0190b
import Theorems.hex_82.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0191b
import Theorems.hex_50.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0192b
import Theorems.hex_ac.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0193b
import Theorems.hex_ef.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0194b
import Theorems.hex_82.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0195b
import Theorems.hex_d6.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0196b
import Theorems.hex_6a.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0197b
import Theorems.hex_4e.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0198b
import Theorems.hex_5b.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0199b
import Theorems.hex_8d.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0200b

set_option maxRecDepth 200000
theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52123500 <= b) (hhi : b < 52124000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52123520
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0176b b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52123540
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0177b b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52123560
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0178b b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52123580
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0179b b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52123600
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0180b b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52123620
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0181b b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52123640
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0182b b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52123660
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0183b b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52123680
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0184b b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52123700
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0185b b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52123720
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0186b b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52123740
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0187b b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52123760
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0188b b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52123780
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0189b b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52123800
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0190b b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52123820
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0191b b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52123840
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0192b b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52123860
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0193b b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52123880
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0194b b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52123900
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0195b b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52123920
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0196b b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52123940
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0197b b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52123960
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0198b b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52123980
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0199b b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k0200b b hb (by omega) (by omega)
