-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_23
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:41:33.441815+00:00
-- url     : https://prove2.me/submissions/289f8139-334b-4298-ac14-2e6605baa368

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_de.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_23_b52999575
import Theorems.hex_3b.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_23_b52999576
import Theorems.hex_d1.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_23_b52999577
import Theorems.hex_68.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_23_b52999578
import Theorems.hex_02.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_23_b52999579
import Theorems.hex_54.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_23_b52999580
import Theorems.hex_69.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_23_b52999581
import Theorems.hex_22.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_23_b52999582
import Theorems.hex_a9.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_23_b52999583
import Theorems.hex_a2.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_23_b52999584
import Theorems.hex_48.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_23_b52999585
import Theorems.hex_7a.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_23_b52999586
import Theorems.hex_28.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_23_b52999587
import Theorems.hex_5e.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_23_b52999588
import Theorems.hex_f3.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_23_b52999589
import Theorems.hex_cb.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_23_b52999590
import Theorems.hex_14.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_23_b52999591
import Theorems.hex_3f.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_23_b52999592
import Theorems.hex_3d.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_23_b52999593
import Theorems.hex_de.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_23_b52999594
import Theorems.hex_1e.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_23_b52999595
import Theorems.hex_2c.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_23_b52999596
import Theorems.hex_15.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_23_b52999597
import Theorems.hex_85.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_23_b52999598
import Theorems.hex_55.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_23_b52999599

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999575 <= b) (hhi : b < 52999600) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52999576
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999575 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999577
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999576 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999578
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999577 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999579
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999578 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999580
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999579 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999581
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999580 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999582
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999581 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999583
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999582 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999584
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999583 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999585
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999584 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999586
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999585 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999587
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999586 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999588
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999587 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999589
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999588 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999590
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999589 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999591
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999590 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999592
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999591 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999593
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999592 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999594
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999593 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999595
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999594 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999596
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999595 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999597
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999596 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999598
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999597 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999599
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999598 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999599 b hb (by omega) (by omega)
