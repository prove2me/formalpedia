-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s66b
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-19T08:58:44.397389+00:00
-- url     : https://prove2.me/submissions/a8ca54e2-229a-4d57-b862-869212c0f79d

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_25.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1626b
import Theorems.hex_b8.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1627b
import Theorems.hex_fb.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1628b
import Theorems.hex_c1.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1629b
import Theorems.hex_ab.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1630b
import Theorems.hex_ad.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1631b
import Theorems.hex_1d.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1632b
import Theorems.hex_00.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1633b
import Theorems.hex_07.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1634b
import Theorems.hex_2c.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1635b
import Theorems.hex_f4.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1636b
import Theorems.hex_0d.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1637b
import Theorems.hex_f6.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1638b
import Theorems.hex_4b.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1639b
import Theorems.hex_52.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1640b
import Theorems.hex_60.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1641b
import Theorems.hex_73.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1642b
import Theorems.hex_60.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1643b
import Theorems.hex_9a.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1644b
import Theorems.hex_a8.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1645b
import Theorems.hex_4f.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1646b
import Theorems.hex_ae.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1647b
import Theorems.hex_c8.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1648b
import Theorems.hex_4c.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1649b
import Theorems.hex_8a.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1650b

set_option maxRecDepth 200000
theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52192500 <= b) (hhi : b < 52193000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52192520
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1626b b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52192540
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1627b b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52192560
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1628b b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52192580
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1629b b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52192600
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1630b b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52192620
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1631b b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52192640
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1632b b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52192660
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1633b b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52192680
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1634b b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52192700
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1635b b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52192720
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1636b b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52192740
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1637b b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52192760
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1638b b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52192780
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1639b b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52192800
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1640b b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52192820
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1641b b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52192840
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1642b b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52192860
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1643b b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52192880
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1644b b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52192900
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1645b b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52192920
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1646b b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52192940
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1647b b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52192960
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1648b b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52192980
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1649b b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1650b b hb (by omega) (by omega)
