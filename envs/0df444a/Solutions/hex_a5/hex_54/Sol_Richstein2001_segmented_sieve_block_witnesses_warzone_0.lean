-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_0
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T14:53:03.052479+00:00
-- url     : https://prove2.me/submissions/87f694e5-aa44-4a5b-a0f9-bc9ca0fe56ed

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_cb.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999000
import Theorems.hex_99.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999001
import Theorems.hex_b0.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999002
import Theorems.hex_e8.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999003
import Theorems.hex_0c.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999004
import Theorems.hex_1c.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999005
import Theorems.hex_44.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999006
import Theorems.hex_da.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999007
import Theorems.hex_60.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999008
import Theorems.hex_13.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999009
import Theorems.hex_43.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999010
import Theorems.hex_b5.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999011
import Theorems.hex_f6.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999012
import Theorems.hex_cc.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999013
import Theorems.hex_82.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999014
import Theorems.hex_82.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999015
import Theorems.hex_33.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999016
import Theorems.hex_89.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999017
import Theorems.hex_05.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999018
import Theorems.hex_9f.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999019
import Theorems.hex_5d.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999020
import Theorems.hex_22.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999021
import Theorems.hex_3e.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999022
import Theorems.hex_25.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999023
import Theorems.hex_dd.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999024

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999000 <= b) (hhi : b < 52999025) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52999001
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999000 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999002
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999001 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999003
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999002 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999004
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999003 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52999005
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999004 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52999006
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999005 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52999007
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999006 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52999008
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999007 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52999009
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999008 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52999010
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999009 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52999011
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999010 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52999012
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999011 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52999013
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999012 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52999014
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999013 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52999015
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999014 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52999016
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999015 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52999017
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999016 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52999018
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999017 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52999019
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999018 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52999020
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999019 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52999021
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999020 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52999022
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999021 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52999023
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999022 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52999024
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999023 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999024 b hb (by omega) (by omega)
