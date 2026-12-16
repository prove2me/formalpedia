-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_27
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:54:37.996567+00:00
-- url     : https://prove2.me/submissions/722ac1bc-e108-4464-b0b5-08954c34db67

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_8a.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_27_b52999675
import Theorems.hex_73.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_27_b52999676
import Theorems.hex_98.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_27_b52999677
import Theorems.hex_9d.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_27_b52999678
import Theorems.hex_b2.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_27_b52999679
import Theorems.hex_70.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_27_b52999680
import Theorems.hex_15.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_27_b52999681
import Theorems.hex_ec.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_27_b52999682
import Theorems.hex_d1.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_27_b52999683
import Theorems.hex_5f.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_27_b52999684
import Theorems.hex_2d.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_27_b52999685
import Theorems.hex_70.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_27_b52999686
import Theorems.hex_5c.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_27_b52999687
import Theorems.hex_e3.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_27_b52999688
import Theorems.hex_45.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_27_b52999689
import Theorems.hex_cf.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_27_b52999690
import Theorems.hex_74.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_27_b52999691
import Theorems.hex_f3.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_27_b52999692
import Theorems.hex_38.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_27_b52999693
import Theorems.hex_25.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_27_b52999694
import Theorems.hex_e8.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_27_b52999695
import Theorems.hex_1e.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_27_b52999696
import Theorems.hex_83.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_27_b52999697
import Theorems.hex_75.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_27_b52999698
import Theorems.hex_70.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_27_b52999699

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999675 <= b) (hhi : b < 52999700) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52999676
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999675 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999677
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999676 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999678
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999677 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999679
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999678 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999680
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999679 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999681
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999680 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999682
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999681 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999683
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999682 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999684
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999683 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999685
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999684 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999686
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999685 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999687
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999686 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999688
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999687 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999689
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999688 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999690
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999689 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999691
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999690 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999692
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999691 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999693
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999692 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999694
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999693 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999695
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999694 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999696
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999695 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999697
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999696 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999698
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999697 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999699
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999698 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999699 b hb (by omega) (by omega)
