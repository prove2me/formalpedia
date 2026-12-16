-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_40
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:25:39.070478+00:00
-- url     : https://prove2.me/submissions/158e0e03-876b-4774-b69e-b6641dd41826

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_9c.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_40_b52065000
import Theorems.hex_c6.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_40_b52065001
import Theorems.hex_82.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_40_b52065002
import Theorems.hex_34.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_40_b52065003
import Theorems.hex_03.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_40_b52065004
import Theorems.hex_78.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_40_b52065005
import Theorems.hex_f9.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_40_b52065006
import Theorems.hex_9e.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_40_b52065007
import Theorems.hex_47.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_40_b52065008
import Theorems.hex_1d.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_40_b52065009
import Theorems.hex_f5.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_40_b52065010
import Theorems.hex_04.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_40_b52065011
import Theorems.hex_0e.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_40_b52065012
import Theorems.hex_70.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_40_b52065013
import Theorems.hex_77.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_40_b52065014
import Theorems.hex_6d.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_40_b52065015
import Theorems.hex_0c.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_40_b52065016
import Theorems.hex_02.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_40_b52065017
import Theorems.hex_56.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_40_b52065018
import Theorems.hex_3a.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_40_b52065019
import Theorems.hex_a3.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_40_b52065020
import Theorems.hex_79.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_40_b52065021
import Theorems.hex_b4.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_40_b52065022
import Theorems.hex_a0.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_40_b52065023
import Theorems.hex_b5.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_40_b52065024

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52065000 <= b) (hhi : b < 52065025) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52065001
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065000 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52065002
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065001 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52065003
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065002 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52065004
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065003 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52065005
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065004 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52065006
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065005 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52065007
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065006 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52065008
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065007 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52065009
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065008 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52065010
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065009 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52065011
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065010 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52065012
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065011 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52065013
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065012 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52065014
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065013 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52065015
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065014 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52065016
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065015 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52065017
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065016 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52065018
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065017 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52065019
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065018 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52065020
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065019 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52065021
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065020 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52065022
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065021 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52065023
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065022 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52065024
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065023 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065024 b hb (by omega) (by omega)
