-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_43
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:35:28.54938+00:00
-- url     : https://prove2.me/submissions/fe126ee1-3b23-4a2f-bbfa-8eb52c2ac79d

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_bb.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_43_b52065075
import Theorems.hex_9d.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_43_b52065076
import Theorems.hex_99.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_43_b52065077
import Theorems.hex_0a.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_43_b52065078
import Theorems.hex_ca.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_43_b52065079
import Theorems.hex_6d.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_43_b52065080
import Theorems.hex_26.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_43_b52065081
import Theorems.hex_7d.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_43_b52065082
import Theorems.hex_c5.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_43_b52065083
import Theorems.hex_46.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_43_b52065084
import Theorems.hex_e2.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_43_b52065085
import Theorems.hex_c7.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_43_b52065086
import Theorems.hex_31.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_43_b52065087
import Theorems.hex_7c.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_43_b52065088
import Theorems.hex_b7.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_43_b52065089
import Theorems.hex_eb.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_43_b52065090
import Theorems.hex_41.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_43_b52065091
import Theorems.hex_7f.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_43_b52065092
import Theorems.hex_05.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_43_b52065093
import Theorems.hex_e3.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_43_b52065094
import Theorems.hex_a8.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_43_b52065095
import Theorems.hex_e4.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_43_b52065096
import Theorems.hex_1c.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_43_b52065097
import Theorems.hex_64.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_43_b52065098
import Theorems.hex_2a.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_43_b52065099

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52065075 <= b) (hhi : b < 52065100) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52065076
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065075 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52065077
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065076 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52065078
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065077 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52065079
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065078 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52065080
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065079 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52065081
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065080 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52065082
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065081 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52065083
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065082 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52065084
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065083 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52065085
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065084 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52065086
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065085 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52065087
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065086 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52065088
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065087 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52065089
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065088 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52065090
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065089 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52065091
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065090 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52065092
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065091 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52065093
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065092 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52065094
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065093 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52065095
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065094 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52065096
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065095 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52065097
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065096 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52065098
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065097 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52065099
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065098 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065099 b hb (by omega) (by omega)
