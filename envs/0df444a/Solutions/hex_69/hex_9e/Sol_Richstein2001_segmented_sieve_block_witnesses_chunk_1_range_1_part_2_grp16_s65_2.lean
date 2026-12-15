-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T00:03:24.053915+00:00
-- url     : https://prove2.me/submissions/451f6928-f984-4115-915d-ee28a934b9ef

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_f3.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c01
import Theorems.hex_ab.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c02
import Theorems.hex_56.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c03
import Theorems.hex_d1.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c04
import Theorems.hex_00.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c05
import Theorems.hex_8d.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c06
import Theorems.hex_1c.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c07
import Theorems.hex_86.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c08
import Theorems.hex_63.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c09
import Theorems.hex_bb.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c10
import Theorems.hex_47.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c11
import Theorems.hex_3b.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c12
import Theorems.hex_02.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c13
import Theorems.hex_40.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c14
import Theorems.hex_bc.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c15
import Theorems.hex_6a.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c16
import Theorems.hex_75.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c17
import Theorems.hex_9c.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c18
import Theorems.hex_c0.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c19
import Theorems.hex_fe.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c20
import Theorems.hex_67.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c21
import Theorems.hex_47.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c22
import Theorems.hex_c0.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c23
import Theorems.hex_77.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c24
import Theorems.hex_f8.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c25
import Theorems.hex_d3.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c26
import Theorems.hex_8f.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c27
import Theorems.hex_32.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c28
import Theorems.hex_44.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c29
import Theorems.hex_5e.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c30
import Theorems.hex_ea.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c31
import Theorems.hex_03.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c32
import Theorems.hex_ac.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c33
import Theorems.hex_1e.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c34
import Theorems.hex_ae.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c35
import Theorems.hex_ae.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c36
import Theorems.hex_f2.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c37
import Theorems.hex_5f.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c38
import Theorems.hex_65.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c39
import Theorems.hex_7f.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c40
import Theorems.hex_0b.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c41
import Theorems.hex_c3.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c42
import Theorems.hex_e0.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c43
import Theorems.hex_c4.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c44
import Theorems.hex_a3.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c45
import Theorems.hex_5b.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c46
import Theorems.hex_98.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c47
import Theorems.hex_e2.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c48
import Theorems.hex_7b.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c49
import Theorems.hex_eb.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c50

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51632000 <= b) (hhi : b < 51632500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases h_1_50 : b < 51632250
  ·
    by_cases h_1_25 : b < 51632130
    ·
      by_cases h_1_13 : b < 51632070
      ·
        by_cases h_1_7 : b < 51632040
        ·
          by_cases h_1_4 : b < 51632020
          ·
            by_cases h_1_2 : b < 51632010
            ·
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c01 b hb (by omega) (by omega)
            ·
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c02 b hb (by omega) (by omega)
          ·
            by_cases h_3_4 : b < 51632030
            ·
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c03 b hb (by omega) (by omega)
            ·
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c04 b hb (by omega) (by omega)
        ·
          by_cases h_5_7 : b < 51632060
          ·
            by_cases h_5_6 : b < 51632050
            ·
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c05 b hb (by omega) (by omega)
            ·
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c06 b hb (by omega) (by omega)
          ·
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c07 b hb (by omega) (by omega)
      ·
        by_cases h_8_13 : b < 51632100
        ·
          by_cases h_8_10 : b < 51632090
          ·
            by_cases h_8_9 : b < 51632080
            ·
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c08 b hb (by omega) (by omega)
            ·
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c09 b hb (by omega) (by omega)
          ·
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c10 b hb (by omega) (by omega)
        ·
          by_cases h_11_13 : b < 51632120
          ·
            by_cases h_11_12 : b < 51632110
            ·
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c11 b hb (by omega) (by omega)
            ·
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c12 b hb (by omega) (by omega)
          ·
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c13 b hb (by omega) (by omega)
    ·
      by_cases h_14_25 : b < 51632190
      ·
        by_cases h_14_19 : b < 51632160
        ·
          by_cases h_14_16 : b < 51632150
          ·
            by_cases h_14_15 : b < 51632140
            ·
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c14 b hb (by omega) (by omega)
            ·
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c15 b hb (by omega) (by omega)
          ·
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c16 b hb (by omega) (by omega)
        ·
          by_cases h_17_19 : b < 51632180
          ·
            by_cases h_17_18 : b < 51632170
            ·
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c17 b hb (by omega) (by omega)
            ·
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c18 b hb (by omega) (by omega)
          ·
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c19 b hb (by omega) (by omega)
      ·
        by_cases h_20_25 : b < 51632220
        ·
          by_cases h_20_22 : b < 51632210
          ·
            by_cases h_20_21 : b < 51632200
            ·
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c20 b hb (by omega) (by omega)
            ·
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c21 b hb (by omega) (by omega)
          ·
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c22 b hb (by omega) (by omega)
        ·
          by_cases h_23_25 : b < 51632240
          ·
            by_cases h_23_24 : b < 51632230
            ·
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c23 b hb (by omega) (by omega)
            ·
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c24 b hb (by omega) (by omega)
          ·
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c25 b hb (by omega) (by omega)
  ·
    by_cases h_26_50 : b < 51632380
    ·
      by_cases h_26_38 : b < 51632320
      ·
        by_cases h_26_32 : b < 51632290
        ·
          by_cases h_26_29 : b < 51632270
          ·
            by_cases h_26_27 : b < 51632260
            ·
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c26 b hb (by omega) (by omega)
            ·
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c27 b hb (by omega) (by omega)
          ·
            by_cases h_28_29 : b < 51632280
            ·
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c28 b hb (by omega) (by omega)
            ·
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c29 b hb (by omega) (by omega)
        ·
          by_cases h_30_32 : b < 51632310
          ·
            by_cases h_30_31 : b < 51632300
            ·
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c30 b hb (by omega) (by omega)
            ·
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c31 b hb (by omega) (by omega)
          ·
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c32 b hb (by omega) (by omega)
      ·
        by_cases h_33_38 : b < 51632350
        ·
          by_cases h_33_35 : b < 51632340
          ·
            by_cases h_33_34 : b < 51632330
            ·
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c33 b hb (by omega) (by omega)
            ·
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c34 b hb (by omega) (by omega)
          ·
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c35 b hb (by omega) (by omega)
        ·
          by_cases h_36_38 : b < 51632370
          ·
            by_cases h_36_37 : b < 51632360
            ·
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c36 b hb (by omega) (by omega)
            ·
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c37 b hb (by omega) (by omega)
          ·
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c38 b hb (by omega) (by omega)
    ·
      by_cases h_39_50 : b < 51632440
      ·
        by_cases h_39_44 : b < 51632410
        ·
          by_cases h_39_41 : b < 51632400
          ·
            by_cases h_39_40 : b < 51632390
            ·
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c39 b hb (by omega) (by omega)
            ·
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c40 b hb (by omega) (by omega)
          ·
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c41 b hb (by omega) (by omega)
        ·
          by_cases h_42_44 : b < 51632430
          ·
            by_cases h_42_43 : b < 51632420
            ·
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c42 b hb (by omega) (by omega)
            ·
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c43 b hb (by omega) (by omega)
          ·
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c44 b hb (by omega) (by omega)
      ·
        by_cases h_45_50 : b < 51632470
        ·
          by_cases h_45_47 : b < 51632460
          ·
            by_cases h_45_46 : b < 51632450
            ·
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c45 b hb (by omega) (by omega)
            ·
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c46 b hb (by omega) (by omega)
          ·
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c47 b hb (by omega) (by omega)
        ·
          by_cases h_48_50 : b < 51632490
          ·
            by_cases h_48_49 : b < 51632480
            ·
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c48 b hb (by omega) (by omega)
            ·
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c49 b hb (by omega) (by omega)
          ·
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c50 b hb (by omega) (by omega)
