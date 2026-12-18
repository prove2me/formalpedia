-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_s79
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-18T00:58:12.388104+00:00
-- url     : https://prove2.me/submissions/a3553710-4f49-4268-94d0-f9ee142ee934

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_95.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1986
import Theorems.hex_54.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1987
import Theorems.hex_2e.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1988
import Theorems.hex_8c.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1989
import Theorems.hex_2f.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1990
import Theorems.hex_9e.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1991
import Theorems.hex_e0.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1992
import Theorems.hex_7c.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1993
import Theorems.hex_74.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1994
import Theorems.hex_ec.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1995
import Theorems.hex_58.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1996
import Theorems.hex_b6.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1997
import Theorems.hex_c3.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1998
import Theorems.hex_11.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1999
import Theorems.hex_59.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k2000
import Theorems.hex_75.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k2001
import Theorems.hex_5e.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k2002
import Theorems.hex_05.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k2003
import Theorems.hex_0c.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k2004
import Theorems.hex_ac.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k2005
import Theorems.hex_49.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k2006
import Theorems.hex_ea.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k2007
import Theorems.hex_07.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k2008
import Theorems.hex_c9.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k2009
import Theorems.hex_52.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k2010

set_option maxRecDepth 200000
theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52919000 <= b) (hhi : b < 52919500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52919020
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1986 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52919040
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1987 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52919060
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1988 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52919080
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1989 b hb (by omega) hk3
        ·
          by_cases hk4 : b < 52919100
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1990 b hb (by omega) hk4
          ·
            by_cases hk5 : b < 52919120
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1991 b hb (by omega) hk5
            ·
              by_cases hk6 : b < 52919140
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1992 b hb (by omega) hk6
              ·
                by_cases hk7 : b < 52919160
                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1993 b hb (by omega) hk7
                ·
                  by_cases hk8 : b < 52919180
                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1994 b hb (by omega) hk8
                  ·
                    by_cases hk9 : b < 52919200
                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1995 b hb (by omega) hk9
                    ·
                      by_cases hk10 : b < 52919220
                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1996 b hb (by omega) hk10
                      ·
                        by_cases hk11 : b < 52919240
                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1997 b hb (by omega) hk11
                        ·
                          by_cases hk12 : b < 52919260
                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1998 b hb (by omega) hk12
                          ·
                            by_cases hk13 : b < 52919280
                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1999 b hb (by omega) hk13
                            ·
                              by_cases hk14 : b < 52919300
                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k2000 b hb (by omega) hk14
                              ·
                                by_cases hk15 : b < 52919320
                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k2001 b hb (by omega) hk15
                                ·
                                  by_cases hk16 : b < 52919340
                                  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k2002 b hb (by omega) hk16
                                  ·
                                    by_cases hk17 : b < 52919360
                                    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k2003 b hb (by omega) hk17
                                    ·
                                      by_cases hk18 : b < 52919380
                                      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k2004 b hb (by omega) hk18
                                      ·
                                        by_cases hk19 : b < 52919400
                                        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k2005 b hb (by omega) hk19
                                        ·
                                          by_cases hk20 : b < 52919420
                                          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k2006 b hb (by omega) hk20
                                          ·
                                            by_cases hk21 : b < 52919440
                                            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k2007 b hb (by omega) hk21
                                            ·
                                              by_cases hk22 : b < 52919460
                                              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k2008 b hb (by omega) hk22
                                              ·
                                                by_cases hk23 : b < 52919480
                                                · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k2009 b hb (by omega) hk23
                                                ·
                                                  exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k2010 b hb (by omega) (by omega)
