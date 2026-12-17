-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_41
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-17T00:20:13.320548+00:00
-- url     : https://prove2.me/submissions/1008ce98-b3d7-4000-862a-d988af1581f1

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_7c.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_41_b52065025
import Theorems.hex_40.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_41_b52065026
import Theorems.hex_c7.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_41_b52065027
import Theorems.hex_65.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_41_b52065028
import Theorems.hex_59.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_41_b52065029
import Theorems.hex_b7.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_41_b52065030
import Theorems.hex_8f.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_41_b52065031
import Theorems.hex_1f.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_41_b52065032
import Theorems.hex_4c.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_41_b52065033
import Theorems.hex_9e.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_41_b52065034
import Theorems.hex_c6.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_41_b52065035
import Theorems.hex_9e.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_41_b52065036
import Theorems.hex_d8.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_41_b52065037
import Theorems.hex_7a.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_41_b52065038
import Theorems.hex_aa.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_41_b52065039
import Theorems.hex_56.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_41_b52065040
import Theorems.hex_41.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_41_b52065041
import Theorems.hex_03.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_41_b52065042
import Theorems.hex_8b.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_41_b52065043
import Theorems.hex_6a.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_41_b52065044
import Theorems.hex_75.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_41_b52065045
import Theorems.hex_d2.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_41_b52065046
import Theorems.hex_22.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_41_b52065047
import Theorems.hex_cb.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_41_b52065048
import Theorems.hex_a7.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_41_b52065049

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52065025 <= b) (hhi : b < 52065050) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52065026
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065025 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52065027
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065026 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52065028
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065027 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52065029
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065028 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52065030
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065029 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52065031
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065030 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52065032
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065031 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52065033
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065032 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52065034
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065033 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52065035
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065034 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52065036
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065035 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52065037
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065036 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52065038
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065037 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52065039
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065038 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52065040
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065039 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52065041
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065040 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52065042
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065041 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52065043
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065042 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52065044
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065043 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52065045
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065044 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52065046
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065045 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52065047
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065046 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52065048
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065047 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52065049
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065048 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065049 b hb (by omega) (by omega)
