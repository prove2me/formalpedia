-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_38
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:42:56.283697+00:00
-- url     : https://prove2.me/submissions/f2e42d92-1862-48dc-aae3-3d831062eec6

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_d6.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_38_b52999950
import Theorems.hex_97.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_38_b52999951
import Theorems.hex_54.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_38_b52999952
import Theorems.hex_c7.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_38_b52999953
import Theorems.hex_b0.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_38_b52999954
import Theorems.hex_83.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_38_b52999955
import Theorems.hex_15.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_38_b52999956
import Theorems.hex_b4.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_38_b52999957
import Theorems.hex_51.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_38_b52999958
import Theorems.hex_67.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_38_b52999959
import Theorems.hex_5f.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_38_b52999960
import Theorems.hex_39.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_38_b52999961
import Theorems.hex_27.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_38_b52999962
import Theorems.hex_db.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_38_b52999963
import Theorems.hex_5d.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_38_b52999964
import Theorems.hex_bb.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_38_b52999965
import Theorems.hex_5a.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_38_b52999966
import Theorems.hex_12.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_38_b52999967
import Theorems.hex_cb.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_38_b52999968
import Theorems.hex_d0.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_38_b52999969
import Theorems.hex_07.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_38_b52999970
import Theorems.hex_26.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_38_b52999971
import Theorems.hex_8f.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_38_b52999972
import Theorems.hex_8a.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_38_b52999973
import Theorems.hex_5a.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_38_b52999974

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999950 <= b) (hhi : b < 52999975) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52999951
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999950 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999952
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999951 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999953
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999952 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999954
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999953 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999955
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999954 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999956
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999955 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999957
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999956 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999958
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999957 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999959
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999958 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999960
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999959 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999961
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999960 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999962
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999961 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999963
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999962 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999964
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999963 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999965
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999964 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999966
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999965 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999967
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999966 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999968
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999967 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999969
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999968 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999970
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999969 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999971
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999970 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999972
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999971 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999973
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999972 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999974
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999973 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999974 b hb (by omega) (by omega)
