-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s46b
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-19T09:55:48.989861+00:00
-- url     : https://prove2.me/submissions/465722a1-9ad9-4598-b6cc-449b81d3fc11

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_5d.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1126b
import Theorems.hex_91.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1127b
import Theorems.hex_c2.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1128b
import Theorems.hex_7d.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1129b
import Theorems.hex_4e.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1130b
import Theorems.hex_c9.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1131b
import Theorems.hex_c3.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1132b
import Theorems.hex_d9.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1133b
import Theorems.hex_a3.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1134b
import Theorems.hex_e6.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1135b
import Theorems.hex_8f.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1136b
import Theorems.hex_7d.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1137b
import Theorems.hex_de.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1138b
import Theorems.hex_39.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1139b
import Theorems.hex_4f.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1140b
import Theorems.hex_59.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1141b
import Theorems.hex_f2.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1142b
import Theorems.hex_d2.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1143b
import Theorems.hex_98.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1144b
import Theorems.hex_78.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1145b
import Theorems.hex_d3.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1146b
import Theorems.hex_68.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1147b
import Theorems.hex_dc.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1148b
import Theorems.hex_1e.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1149b
import Theorems.hex_c4.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1150b_h1
import Theorems.hex_36.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1150b_h2

set_option maxRecDepth 200000
theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52182500 <= b) (hhi : b < 52183000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52182520
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1126b b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52182540
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1127b b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52182560
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1128b b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52182580
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1129b b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52182600
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1130b b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52182620
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1131b b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52182640
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1132b b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52182660
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1133b b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52182680
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1134b b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52182700
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1135b b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52182720
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1136b b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52182740
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1137b b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52182760
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1138b b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52182780
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1139b b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52182800
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1140b b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52182820
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1141b b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52182840
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1142b b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52182860
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1143b b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52182880
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1144b b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52182900
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1145b b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52182920
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1146b b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52182940
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1147b b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52182960
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1148b b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52182980
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1149b b hb (by omega) hk23
                                                ·
                                                  by_cases hk24 : b < 52182990
                                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1150b_h1 b hb (by omega) hk24
                                                  ·
                                                    exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_k1150b_h2 b hb (by omega) (by omega)
