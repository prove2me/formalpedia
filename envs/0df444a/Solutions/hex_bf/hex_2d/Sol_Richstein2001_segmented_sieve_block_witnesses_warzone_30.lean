-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_30
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:08:18.89799+00:00
-- url     : https://prove2.me/submissions/ab333af1-f1c3-42e3-94ed-f018b0a7993b

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_be.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_30_b52999750
import Theorems.hex_25.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_30_b52999751
import Theorems.hex_0c.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_30_b52999752
import Theorems.hex_a1.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_30_b52999753
import Theorems.hex_c4.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_30_b52999754
import Theorems.hex_45.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_30_b52999755
import Theorems.hex_20.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_30_b52999756
import Theorems.hex_a8.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_30_b52999757
import Theorems.hex_7c.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_30_b52999758
import Theorems.hex_a2.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_30_b52999759
import Theorems.hex_8d.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_30_b52999760
import Theorems.hex_95.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_30_b52999761
import Theorems.hex_dc.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_30_b52999762
import Theorems.hex_c9.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_30_b52999763
import Theorems.hex_25.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_30_b52999764
import Theorems.hex_5a.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_30_b52999765
import Theorems.hex_85.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_30_b52999766
import Theorems.hex_93.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_30_b52999767
import Theorems.hex_61.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_30_b52999768
import Theorems.hex_e1.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_30_b52999769
import Theorems.hex_20.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_30_b52999770
import Theorems.hex_49.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_30_b52999771
import Theorems.hex_97.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_30_b52999772
import Theorems.hex_b1.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_30_b52999773
import Theorems.hex_fc.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_30_b52999774

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999750 <= b) (hhi : b < 52999775) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52999751
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999750 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999752
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999751 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999753
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999752 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999754
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999753 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999755
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999754 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999756
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999755 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999757
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999756 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999758
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999757 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999759
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999758 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999760
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999759 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999761
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999760 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999762
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999761 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999763
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999762 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999764
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999763 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999765
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999764 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999766
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999765 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999767
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999766 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999768
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999767 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999769
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999768 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999770
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999769 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999771
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999770 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999772
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999771 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999773
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999772 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999774
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999773 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999774 b hb (by omega) (by omega)
