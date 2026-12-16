-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_22
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:41:28.557224+00:00
-- url     : https://prove2.me/submissions/dae61e7b-4c86-4362-89a6-07b0a937267b

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_89.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_22_b52999550
import Theorems.hex_f4.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_22_b52999551
import Theorems.hex_37.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_22_b52999552
import Theorems.hex_30.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_22_b52999553
import Theorems.hex_5d.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_22_b52999554
import Theorems.hex_9c.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_22_b52999555
import Theorems.hex_b6.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_22_b52999556
import Theorems.hex_b0.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_22_b52999557
import Theorems.hex_1f.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_22_b52999558
import Theorems.hex_2b.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_22_b52999559
import Theorems.hex_b9.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_22_b52999560
import Theorems.hex_80.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_22_b52999561
import Theorems.hex_6a.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_22_b52999562
import Theorems.hex_c2.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_22_b52999563
import Theorems.hex_aa.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_22_b52999564
import Theorems.hex_22.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_22_b52999565
import Theorems.hex_01.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_22_b52999566
import Theorems.hex_b3.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_22_b52999567
import Theorems.hex_eb.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_22_b52999568
import Theorems.hex_c5.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_22_b52999569
import Theorems.hex_80.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_22_b52999570
import Theorems.hex_fd.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_22_b52999571
import Theorems.hex_9a.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_22_b52999572
import Theorems.hex_f8.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_22_b52999573
import Theorems.hex_13.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_22_b52999574

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999550 <= b) (hhi : b < 52999575) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52999551
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_22_b52999550 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999552
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_22_b52999551 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999553
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_22_b52999552 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999554
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_22_b52999553 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999555
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_22_b52999554 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999556
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_22_b52999555 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999557
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_22_b52999556 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999558
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_22_b52999557 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999559
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_22_b52999558 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999560
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_22_b52999559 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999561
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_22_b52999560 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999562
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_22_b52999561 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999563
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_22_b52999562 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999564
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_22_b52999563 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999565
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_22_b52999564 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999566
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_22_b52999565 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999567
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_22_b52999566 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999568
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_22_b52999567 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999569
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_22_b52999568 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999570
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_22_b52999569 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999571
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_22_b52999570 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999572
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_22_b52999571 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999573
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_22_b52999572 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999574
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_22_b52999573 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_22_b52999574 b hb (by omega) (by omega)
