-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_20
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:41:18.665494+00:00
-- url     : https://prove2.me/submissions/4e5cdc0e-831b-4f79-a98c-3579cf41aa05

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_e7.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_20_b52999500
import Theorems.hex_f2.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_20_b52999501
import Theorems.hex_85.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_20_b52999502
import Theorems.hex_0d.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_20_b52999503
import Theorems.hex_58.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_20_b52999504
import Theorems.hex_69.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_20_b52999505
import Theorems.hex_de.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_20_b52999506
import Theorems.hex_47.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_20_b52999507
import Theorems.hex_54.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_20_b52999508
import Theorems.hex_89.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_20_b52999509
import Theorems.hex_ed.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_20_b52999510
import Theorems.hex_d6.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_20_b52999511
import Theorems.hex_61.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_20_b52999512
import Theorems.hex_95.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_20_b52999513
import Theorems.hex_42.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_20_b52999514
import Theorems.hex_25.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_20_b52999515
import Theorems.hex_89.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_20_b52999516
import Theorems.hex_12.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_20_b52999517
import Theorems.hex_d9.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_20_b52999518
import Theorems.hex_5f.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_20_b52999519
import Theorems.hex_ee.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_20_b52999520
import Theorems.hex_2a.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_20_b52999521
import Theorems.hex_92.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_20_b52999522
import Theorems.hex_2d.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_20_b52999523
import Theorems.hex_09.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_20_b52999524

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999500 <= b) (hhi : b < 52999525) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by
  by_cases hk0 : b < 52999501
  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_20_b52999500 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999502
    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_20_b52999501 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999503
      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_20_b52999502 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999504
        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_20_b52999503 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999505
          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_20_b52999504 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999506
            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_20_b52999505 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999507
              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_20_b52999506 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999508
                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_20_b52999507 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999509
                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_20_b52999508 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999510
                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_20_b52999509 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999511
                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_20_b52999510 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999512
                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_20_b52999511 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999513
                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_20_b52999512 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999514
                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_20_b52999513 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999515
                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_20_b52999514 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999516
                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_20_b52999515 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999517
                                  · exact Richstein2001.segmented_sieve_block_witnesses_warzone_20_b52999516 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999518
                                    · exact Richstein2001.segmented_sieve_block_witnesses_warzone_20_b52999517 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999519
                                      · exact Richstein2001.segmented_sieve_block_witnesses_warzone_20_b52999518 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999520
                                        · exact Richstein2001.segmented_sieve_block_witnesses_warzone_20_b52999519 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999521
                                          · exact Richstein2001.segmented_sieve_block_witnesses_warzone_20_b52999520 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999522
                                            · exact Richstein2001.segmented_sieve_block_witnesses_warzone_20_b52999521 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999523
                                              · exact Richstein2001.segmented_sieve_block_witnesses_warzone_20_b52999522 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999524
                                                · exact Richstein2001.segmented_sieve_block_witnesses_warzone_20_b52999523 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_warzone_20_b52999524 b hb (by omega) (by omega)
