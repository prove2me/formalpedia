-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_s65b
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-19T02:10:34.893464+00:00
-- url     : https://prove2.me/submissions/3d7bd873-1e15-4f13-9ccf-15952bf6d6c7

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_d5.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1601b
import Theorems.hex_27.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1602b
import Theorems.hex_8c.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1603b
import Theorems.hex_15.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1604b
import Theorems.hex_7e.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1605b
import Theorems.hex_93.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1606b
import Theorems.hex_9a.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1607b
import Theorems.hex_2f.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1608b
import Theorems.hex_fd.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1609b
import Theorems.hex_4c.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1610b
import Theorems.hex_f7.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1611b
import Theorems.hex_9d.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1612b
import Theorems.hex_21.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1613b
import Theorems.hex_5d.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1614b
import Theorems.hex_d4.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1615b
import Theorems.hex_7c.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1616b
import Theorems.hex_bc.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1617b
import Theorems.hex_53.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1618b
import Theorems.hex_28.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1619b
import Theorems.hex_09.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1620b
import Theorems.hex_18.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1621b
import Theorems.hex_94.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1622b
import Theorems.hex_cb.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1623b
import Theorems.hex_15.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1624b
import Theorems.hex_d7.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1625b

set_option maxRecDepth 200000
theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52152000 <= b) (hhi : b < 52152500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52152020
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1601b b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52152040
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1602b b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52152060
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1603b b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52152080
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1604b b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52152100
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1605b b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52152120
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1606b b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52152140
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1607b b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52152160
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1608b b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52152180
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1609b b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52152200
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1610b b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52152220
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1611b b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52152240
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1612b b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52152260
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1613b b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52152280
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1614b b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52152300
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1615b b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52152320
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1616b b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52152340
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1617b b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52152360
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1618b b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52152380
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1619b b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52152400
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1620b b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52152420
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1621b b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52152440
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1622b b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52152460
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1623b b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52152480
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1624b b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1625b b hb (by omega) (by omega)
