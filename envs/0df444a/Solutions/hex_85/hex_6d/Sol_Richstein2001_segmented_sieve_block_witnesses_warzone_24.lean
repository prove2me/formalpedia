-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_24
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:41:38.666487+00:00
-- url     : https://prove2.me/submissions/5a96a38c-50b3-4623-9daf-a227747b7beb

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_08.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_24_b52999600
import Theorems.hex_b1.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_24_b52999601
import Theorems.hex_2c.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_24_b52999602
import Theorems.hex_04.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_24_b52999603
import Theorems.hex_7d.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_24_b52999604
import Theorems.hex_d1.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_24_b52999605
import Theorems.hex_13.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_24_b52999606
import Theorems.hex_66.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_24_b52999607
import Theorems.hex_9b.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_24_b52999608
import Theorems.hex_5a.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_24_b52999609
import Theorems.hex_b6.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_24_b52999610
import Theorems.hex_a9.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_24_b52999611
import Theorems.hex_71.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_24_b52999612
import Theorems.hex_0a.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_24_b52999613
import Theorems.hex_29.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_24_b52999614
import Theorems.hex_d2.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_24_b52999615
import Theorems.hex_d1.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_24_b52999616
import Theorems.hex_6d.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_24_b52999617
import Theorems.hex_06.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_24_b52999618
import Theorems.hex_37.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_24_b52999619
import Theorems.hex_39.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_24_b52999620
import Theorems.hex_a0.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_24_b52999621
import Theorems.hex_56.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_24_b52999622
import Theorems.hex_8d.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_24_b52999623
import Theorems.hex_95.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_24_b52999624

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999600 <= b) (hhi : b < 52999625) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52999601
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999600 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999602
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999601 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999603
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999602 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999604
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999603 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999605
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999604 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999606
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999605 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999607
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999606 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999608
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999607 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999609
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999608 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999610
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999609 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999611
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999610 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999612
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999611 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999613
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999612 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999614
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999613 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999615
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999614 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999616
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999615 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999617
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999616 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999618
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999617 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999619
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999618 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999620
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999619 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999621
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999620 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999622
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999621 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999623
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999622 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999624
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999623 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999624 b hb (by omega) (by omega)
