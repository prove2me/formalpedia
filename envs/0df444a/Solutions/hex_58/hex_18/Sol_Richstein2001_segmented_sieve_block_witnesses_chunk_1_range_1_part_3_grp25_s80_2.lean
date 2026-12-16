-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp25_s80
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:44:43.543548+00:00
-- url     : https://prove2.me/submissions/12ec0ae0-d1ce-41b5-88b4-0f5c01f84af6

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_9a.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_20
import Theorems.hex_cd.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_21
import Theorems.hex_af.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_22
import Theorems.hex_b7.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_23
import Theorems.hex_85.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_24
import Theorems.hex_42.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_25
import Theorems.hex_a9.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_26
import Theorems.hex_6d.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_27
import Theorems.hex_fe.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_28
import Theorems.hex_2f.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_29
import Theorems.hex_bf.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_30
import Theorems.hex_54.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_31
import Theorems.hex_fb.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_32
import Theorems.hex_c3.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_33
import Theorems.hex_ee.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_34
import Theorems.hex_9a.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_35
import Theorems.hex_34.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_36
import Theorems.hex_96.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_37
import Theorems.hex_6f.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_38
import Theorems.hex_07.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_39

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999500 <= b) (hhi : b < 53000000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52999525
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_20 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999550
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_21 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999575
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_22 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999600
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_23 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999625
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_24 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999650
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_25 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999675
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_26 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999700
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_27 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999725
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_28 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999750
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_29 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999775
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_30 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999800
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_31 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999825
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_32 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999850
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_33 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999875
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_34 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999900
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_35 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999925
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_36 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999950
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_37 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999975
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_38 b hb (by omega) hk18
                                      ·
                                        exact Richstein2001.segmented_sieve_block_witnesses_warzone_39 b hb (by omega) (by omega)
