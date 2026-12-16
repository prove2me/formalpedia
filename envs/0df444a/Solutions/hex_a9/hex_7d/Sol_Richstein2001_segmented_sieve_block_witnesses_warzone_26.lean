-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_26
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:48:51.752489+00:00
-- url     : https://prove2.me/submissions/e091dd04-2572-4da0-9341-45c009fd3dd4

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_aa.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_26_b52999650
import Theorems.hex_4d.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_26_b52999651
import Theorems.hex_f5.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_26_b52999652
import Theorems.hex_d1.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_26_b52999653
import Theorems.hex_e8.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_26_b52999654
import Theorems.hex_46.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_26_b52999655
import Theorems.hex_89.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_26_b52999656
import Theorems.hex_9f.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_26_b52999657
import Theorems.hex_c5.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_26_b52999658
import Theorems.hex_15.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_26_b52999659
import Theorems.hex_6a.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_26_b52999660
import Theorems.hex_cf.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_26_b52999661
import Theorems.hex_08.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_26_b52999662
import Theorems.hex_e2.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_26_b52999663
import Theorems.hex_4b.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_26_b52999664
import Theorems.hex_bf.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_26_b52999665
import Theorems.hex_d8.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_26_b52999666
import Theorems.hex_fd.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_26_b52999667
import Theorems.hex_10.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_26_b52999668
import Theorems.hex_6b.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_26_b52999669
import Theorems.hex_55.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_26_b52999670
import Theorems.hex_c4.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_26_b52999671
import Theorems.hex_5b.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_26_b52999672
import Theorems.hex_a0.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_26_b52999673
import Theorems.hex_7f.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_26_b52999674

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999650 <= b) (hhi : b < 52999675) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52999651
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999650 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999652
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999651 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999653
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999652 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999654
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999653 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999655
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999654 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999656
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999655 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999657
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999656 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999658
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999657 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999659
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999658 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999660
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999659 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999661
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999660 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999662
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999661 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999663
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999662 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999664
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999663 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999665
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999664 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999666
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999665 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999667
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999666 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999668
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999667 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999669
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999668 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999670
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999669 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999671
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999670 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999672
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999671 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999673
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999672 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999674
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999673 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999674 b hb (by omega) (by omega)
