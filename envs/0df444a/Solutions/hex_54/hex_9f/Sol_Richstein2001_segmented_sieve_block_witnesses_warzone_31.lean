-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_31
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:15:43.083482+00:00
-- url     : https://prove2.me/submissions/83930cde-19d9-4228-8238-bebefa66154c

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_5e.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_31_b52999775
import Theorems.hex_1c.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_31_b52999776
import Theorems.hex_bd.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_31_b52999777
import Theorems.hex_b0.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_31_b52999778
import Theorems.hex_81.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_31_b52999779
import Theorems.hex_08.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_31_b52999780
import Theorems.hex_b5.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_31_b52999781
import Theorems.hex_fd.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_31_b52999782
import Theorems.hex_68.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_31_b52999783
import Theorems.hex_ea.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_31_b52999784
import Theorems.hex_82.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_31_b52999785
import Theorems.hex_38.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_31_b52999786
import Theorems.hex_be.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_31_b52999787
import Theorems.hex_4b.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_31_b52999788
import Theorems.hex_e6.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_31_b52999789
import Theorems.hex_18.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_31_b52999790
import Theorems.hex_c1.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_31_b52999791
import Theorems.hex_d9.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_31_b52999792
import Theorems.hex_da.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_31_b52999793
import Theorems.hex_e0.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_31_b52999794
import Theorems.hex_38.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_31_b52999795
import Theorems.hex_7f.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_31_b52999796
import Theorems.hex_88.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_31_b52999797
import Theorems.hex_d5.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_31_b52999798
import Theorems.hex_d8.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_31_b52999799

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999775 <= b) (hhi : b < 52999800) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52999776
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999775 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999777
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999776 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999778
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999777 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999779
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999778 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999780
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999779 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999781
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999780 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999782
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999781 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999783
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999782 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999784
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999783 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999785
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999784 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999786
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999785 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999787
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999786 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999788
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999787 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999789
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999788 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999790
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999789 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999791
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999790 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999792
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999791 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999793
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999792 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999794
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999793 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999795
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999794 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999796
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999795 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999797
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999796 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999798
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999797 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999799
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999798 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999799 b hb (by omega) (by omega)
