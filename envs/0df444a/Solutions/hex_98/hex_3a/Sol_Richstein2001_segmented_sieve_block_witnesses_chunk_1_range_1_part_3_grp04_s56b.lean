-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_s56b
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-19T00:59:33.348987+00:00
-- url     : https://prove2.me/submissions/80009bc7-2558-49bd-a38e-4949f588e5f9

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_32.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1376b
import Theorems.hex_29.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1377b
import Theorems.hex_89.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1378b
import Theorems.hex_7e.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1379b
import Theorems.hex_88.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1380b
import Theorems.hex_6b.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1381b
import Theorems.hex_bb.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1382b
import Theorems.hex_f8.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1383b
import Theorems.hex_97.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1384b
import Theorems.hex_26.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1385b
import Theorems.hex_cd.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1386b
import Theorems.hex_fb.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1387b
import Theorems.hex_29.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1388b
import Theorems.hex_22.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1389b
import Theorems.hex_ce.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1390b
import Theorems.hex_ac.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1391b
import Theorems.hex_0b.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1392b
import Theorems.hex_a9.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1393b
import Theorems.hex_a4.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1394b
import Theorems.hex_a2.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1395b
import Theorems.hex_25.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1396b
import Theorems.hex_83.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1397b
import Theorems.hex_ad.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1398b
import Theorems.hex_eb.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1399b
import Theorems.hex_1e.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1400b

set_option maxRecDepth 200000
theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52147500 <= b) (hhi : b < 52148000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52147520
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1376b b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52147540
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1377b b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52147560
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1378b b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52147580
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1379b b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52147600
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1380b b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52147620
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1381b b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52147640
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1382b b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52147660
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1383b b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52147680
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1384b b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52147700
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1385b b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52147720
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1386b b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52147740
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1387b b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52147760
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1388b b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52147780
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1389b b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52147800
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1390b b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52147820
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1391b b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52147840
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1392b b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52147860
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1393b b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52147880
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1394b b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52147900
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1395b b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52147920
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1396b b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52147940
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1397b b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52147960
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1398b b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52147980
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1399b b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1400b b hb (by omega) (by omega)
