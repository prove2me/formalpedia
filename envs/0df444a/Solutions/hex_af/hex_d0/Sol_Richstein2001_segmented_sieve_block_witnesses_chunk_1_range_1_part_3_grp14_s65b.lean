-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_s65b
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-19T01:53:48.491673+00:00
-- url     : https://prove2.me/submissions/a1454e20-119d-4bc0-aacf-49050f79dd50

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_95.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1601
import Theorems.hex_a3.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1602
import Theorems.hex_59.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1603
import Theorems.hex_76.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1604
import Theorems.hex_ff.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1605
import Theorems.hex_4a.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1606
import Theorems.hex_91.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1607
import Theorems.hex_f6.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1608
import Theorems.hex_cd.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1609
import Theorems.hex_a9.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1610
import Theorems.hex_64.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1611
import Theorems.hex_4e.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1612
import Theorems.hex_4f.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1613
import Theorems.hex_d3.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1614
import Theorems.hex_5b.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1615
import Theorems.hex_04.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1616
import Theorems.hex_03.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1617
import Theorems.hex_5d.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1618
import Theorems.hex_3f.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1619
import Theorems.hex_2d.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1620
import Theorems.hex_28.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1621
import Theorems.hex_af.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1622
import Theorems.hex_b9.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1623
import Theorems.hex_db.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1624
import Theorems.hex_1a.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1625

set_option maxRecDepth 200000
theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52552000 <= b) (hhi : b < 52552500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52552020
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1601 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52552040
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1602 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52552060
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1603 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52552080
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1604 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52552100
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1605 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52552120
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1606 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52552140
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1607 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52552160
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1608 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52552180
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1609 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52552200
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1610 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52552220
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1611 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52552240
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1612 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52552260
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1613 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52552280
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1614 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52552300
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1615 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52552320
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1616 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52552340
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1617 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52552360
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1618 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52552380
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1619 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52552400
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1620 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52552420
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1621 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52552440
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1622 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52552460
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1623 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52552480
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1624 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_k1625 b hb (by omega) (by omega)
