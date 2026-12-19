-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_s61b
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-19T01:29:46.348824+00:00
-- url     : https://prove2.me/submissions/75724f32-f760-4a77-8f3d-e2b8b4255060

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_5a.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1501b
import Theorems.hex_de.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1502b
import Theorems.hex_1e.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1503b
import Theorems.hex_7e.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1504b
import Theorems.hex_3c.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1505b
import Theorems.hex_d7.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1506b
import Theorems.hex_d8.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1507b
import Theorems.hex_dd.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1508b
import Theorems.hex_5f.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1509b
import Theorems.hex_c3.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1510b
import Theorems.hex_a3.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1511b
import Theorems.hex_00.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1512b
import Theorems.hex_af.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1513b
import Theorems.hex_5d.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1514b
import Theorems.hex_7a.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1515b
import Theorems.hex_94.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1516b
import Theorems.hex_eb.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1517b
import Theorems.hex_3c.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1518b
import Theorems.hex_a1.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1519b
import Theorems.hex_2b.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1520b
import Theorems.hex_05.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1521b
import Theorems.hex_d6.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1522b
import Theorems.hex_c0.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1523b
import Theorems.hex_50.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1524b
import Theorems.hex_7b.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1525b

set_option maxRecDepth 200000
theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52150000 <= b) (hhi : b < 52150500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52150020
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1501b b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52150040
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1502b b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52150060
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1503b b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52150080
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1504b b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52150100
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1505b b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52150120
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1506b b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52150140
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1507b b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52150160
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1508b b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52150180
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1509b b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52150200
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1510b b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52150220
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1511b b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52150240
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1512b b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52150260
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1513b b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52150280
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1514b b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52150300
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1515b b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52150320
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1516b b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52150340
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1517b b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52150360
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1518b b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52150380
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1519b b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52150400
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1520b b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52150420
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1521b b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52150440
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1522b b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52150460
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1523b b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52150480
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1524b b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp04_k1525b b hb (by omega) (by omega)
