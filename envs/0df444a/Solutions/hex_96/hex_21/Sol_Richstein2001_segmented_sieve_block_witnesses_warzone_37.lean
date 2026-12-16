-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_37
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:42:51.674503+00:00
-- url     : https://prove2.me/submissions/cf75b752-4c4c-4e8b-a181-f4b3e340f14b

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_a4.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_37_b52999925
import Theorems.hex_cf.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_37_b52999926
import Theorems.hex_68.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_37_b52999927
import Theorems.hex_d1.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_37_b52999928
import Theorems.hex_11.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_37_b52999929
import Theorems.hex_98.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_37_b52999930
import Theorems.hex_fd.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_37_b52999931
import Theorems.hex_d9.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_37_b52999932
import Theorems.hex_d5.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_37_b52999933
import Theorems.hex_52.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_37_b52999934
import Theorems.hex_20.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_37_b52999935
import Theorems.hex_ce.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_37_b52999936
import Theorems.hex_9b.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_37_b52999937
import Theorems.hex_0e.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_37_b52999938
import Theorems.hex_9b.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_37_b52999939
import Theorems.hex_b0.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_37_b52999940
import Theorems.hex_89.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_37_b52999941
import Theorems.hex_ca.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_37_b52999942
import Theorems.hex_94.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_37_b52999943
import Theorems.hex_43.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_37_b52999944
import Theorems.hex_56.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_37_b52999945
import Theorems.hex_c1.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_37_b52999946
import Theorems.hex_93.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_37_b52999947
import Theorems.hex_92.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_37_b52999948
import Theorems.hex_d8.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_37_b52999949

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999925 <= b) (hhi : b < 52999950) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52999926
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999925 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999927
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999926 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999928
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999927 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999929
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999928 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999930
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999929 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999931
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999930 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999932
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999931 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999933
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999932 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999934
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999933 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999935
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999934 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999936
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999935 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999937
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999936 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999938
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999937 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999939
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999938 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999940
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999939 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999941
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999940 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999942
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999941 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999943
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999942 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999944
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999943 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999945
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999944 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999946
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999945 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999947
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999946 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999948
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999947 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999949
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999948 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999949 b hb (by omega) (by omega)
