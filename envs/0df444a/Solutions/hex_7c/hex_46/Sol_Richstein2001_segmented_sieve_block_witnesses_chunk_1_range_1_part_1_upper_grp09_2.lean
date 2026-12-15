-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:08:31.746519+00:00
-- url     : https://prove2.me/submissions/995b5c90-32da-4d1f-8b1d-42101dff7d2e

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_8d.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s01
import Theorems.hex_c4.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s02
import Theorems.hex_19.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s03
import Theorems.hex_99.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s04
import Theorems.hex_87.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s05
import Theorems.hex_38.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s06
import Theorems.hex_e4.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s07
import Theorems.hex_9d.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s08
import Theorems.hex_2e.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s09
import Theorems.hex_e4.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s10
import Theorems.hex_99.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s11
import Theorems.hex_cc.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s12
import Theorems.hex_1b.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s13
import Theorems.hex_74.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s14
import Theorems.hex_a2.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s15
import Theorems.hex_06.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s16
import Theorems.hex_7d.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s17
import Theorems.hex_ef.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s18
import Theorems.hex_ca.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s19
import Theorems.hex_b0.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s20
import Theorems.hex_97.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s21
import Theorems.hex_90.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s22
import Theorems.hex_ff.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s23
import Theorems.hex_b3.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s24
import Theorems.hex_b1.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s25
import Theorems.hex_53.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s26
import Theorems.hex_0d.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s27
import Theorems.hex_fc.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s28
import Theorems.hex_f5.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s29
import Theorems.hex_f0.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s30
import Theorems.hex_e7.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s31
import Theorems.hex_0f.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s32
import Theorems.hex_d0.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s33
import Theorems.hex_42.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s34
import Theorems.hex_1c.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s35
import Theorems.hex_e1.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s36
import Theorems.hex_25.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s37
import Theorems.hex_5e.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s38
import Theorems.hex_16.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s39
import Theorems.hex_f1.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s40
import Theorems.hex_a7.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s41
import Theorems.hex_9d.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s42
import Theorems.hex_09.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s43
import Theorems.hex_da.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s44
import Theorems.hex_5a.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s45
import Theorems.hex_3e.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s46
import Theorems.hex_bb.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s47
import Theorems.hex_de.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s48
import Theorems.hex_ae.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s49
import Theorems.hex_00.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s50
import Theorems.hex_71.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s51
import Theorems.hex_22.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s52
import Theorems.hex_38.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s53
import Theorems.hex_5b.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s54
import Theorems.hex_48.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s55
import Theorems.hex_4f.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s56
import Theorems.hex_dd.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s57
import Theorems.hex_24.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s58
import Theorems.hex_b2.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s59
import Theorems.hex_92.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s60
import Theorems.hex_1d.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s61
import Theorems.hex_cc.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s62
import Theorems.hex_5b.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s63
import Theorems.hex_80.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s64
import Theorems.hex_ea.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s65
import Theorems.hex_49.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s66
import Theorems.hex_cb.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s67
import Theorems.hex_ec.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s68
import Theorems.hex_8f.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s69
import Theorems.hex_b6.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s70
import Theorems.hex_67.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s71
import Theorems.hex_a3.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s72
import Theorems.hex_43.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s73
import Theorems.hex_e5.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s74
import Theorems.hex_84.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s75
import Theorems.hex_5b.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s76
import Theorems.hex_a6.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s77
import Theorems.hex_4b.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s78
import Theorems.hex_54.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s79
import Theorems.hex_f1.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s80
import Theorems.hex_44.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s81
import Theorems.hex_38.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s82
import Theorems.hex_d9.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s83
import Theorems.hex_30.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s84
import Theorems.hex_24.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s85
import Theorems.hex_a4.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s86
import Theorems.hex_d1.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s87
import Theorems.hex_99.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s88
import Theorems.hex_81.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s89
import Theorems.hex_9d.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s90
import Theorems.hex_32.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s91
import Theorems.hex_ea.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s92
import Theorems.hex_97.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s93
import Theorems.hex_3c.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s94
import Theorems.hex_70.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s95
import Theorems.hex_7b.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s96
import Theorems.hex_6b.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s97
import Theorems.hex_0c.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s98
import Theorems.hex_20.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s99

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50406000 <= b) (hhi : b < 50455500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50430500 : b < 50430500 then
    if h_50418000 : b < 50418000 then
      if h_50412000 : b < 50412000 then
        if h_50409000 : b < 50409000 then
          if h_50407500 : b < 50407500 then
            if h_50406500 : b < 50406500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s01 b hb (by omega) (by omega)
            else
              if h_50407000 : b < 50407000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s02 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s03 b hb (by omega) (by omega)
          else
            if h_50408000 : b < 50408000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s04 b hb (by omega) (by omega)
            else
              if h_50408500 : b < 50408500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s05 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s06 b hb (by omega) (by omega)
        else
          if h_50410500 : b < 50410500 then
            if h_50409500 : b < 50409500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s07 b hb (by omega) (by omega)
            else
              if h_50410000 : b < 50410000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s08 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s09 b hb (by omega) (by omega)
          else
            if h_50411000 : b < 50411000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s10 b hb (by omega) (by omega)
            else
              if h_50411500 : b < 50411500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s11 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s12 b hb (by omega) (by omega)
      else
        if h_50415000 : b < 50415000 then
          if h_50413500 : b < 50413500 then
            if h_50412500 : b < 50412500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s13 b hb (by omega) (by omega)
            else
              if h_50413000 : b < 50413000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s14 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s15 b hb (by omega) (by omega)
          else
            if h_50414000 : b < 50414000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s16 b hb (by omega) (by omega)
            else
              if h_50414500 : b < 50414500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s17 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s18 b hb (by omega) (by omega)
        else
          if h_50416500 : b < 50416500 then
            if h_50415500 : b < 50415500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s19 b hb (by omega) (by omega)
            else
              if h_50416000 : b < 50416000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s20 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s21 b hb (by omega) (by omega)
          else
            if h_50417000 : b < 50417000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s22 b hb (by omega) (by omega)
            else
              if h_50417500 : b < 50417500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s23 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s24 b hb (by omega) (by omega)
    else
      if h_50424000 : b < 50424000 then
        if h_50421000 : b < 50421000 then
          if h_50419500 : b < 50419500 then
            if h_50418500 : b < 50418500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s25 b hb (by omega) (by omega)
            else
              if h_50419000 : b < 50419000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s26 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s27 b hb (by omega) (by omega)
          else
            if h_50420000 : b < 50420000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s28 b hb (by omega) (by omega)
            else
              if h_50420500 : b < 50420500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s29 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s30 b hb (by omega) (by omega)
        else
          if h_50422500 : b < 50422500 then
            if h_50421500 : b < 50421500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s31 b hb (by omega) (by omega)
            else
              if h_50422000 : b < 50422000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s32 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s33 b hb (by omega) (by omega)
          else
            if h_50423000 : b < 50423000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s34 b hb (by omega) (by omega)
            else
              if h_50423500 : b < 50423500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s35 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s36 b hb (by omega) (by omega)
      else
        if h_50427000 : b < 50427000 then
          if h_50425500 : b < 50425500 then
            if h_50424500 : b < 50424500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s37 b hb (by omega) (by omega)
            else
              if h_50425000 : b < 50425000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s38 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s39 b hb (by omega) (by omega)
          else
            if h_50426000 : b < 50426000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s40 b hb (by omega) (by omega)
            else
              if h_50426500 : b < 50426500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s41 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s42 b hb (by omega) (by omega)
        else
          if h_50428500 : b < 50428500 then
            if h_50427500 : b < 50427500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s43 b hb (by omega) (by omega)
            else
              if h_50428000 : b < 50428000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s44 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s45 b hb (by omega) (by omega)
          else
            if h_50429500 : b < 50429500 then
              if h_50429000 : b < 50429000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s46 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s47 b hb (by omega) (by omega)
            else
              if h_50430000 : b < 50430000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s48 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s49 b hb (by omega) (by omega)
  else
    if h_50443000 : b < 50443000 then
      if h_50436500 : b < 50436500 then
        if h_50433500 : b < 50433500 then
          if h_50432000 : b < 50432000 then
            if h_50431000 : b < 50431000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s50 b hb (by omega) (by omega)
            else
              if h_50431500 : b < 50431500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s51 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s52 b hb (by omega) (by omega)
          else
            if h_50432500 : b < 50432500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s53 b hb (by omega) (by omega)
            else
              if h_50433000 : b < 50433000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s54 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s55 b hb (by omega) (by omega)
        else
          if h_50435000 : b < 50435000 then
            if h_50434000 : b < 50434000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s56 b hb (by omega) (by omega)
            else
              if h_50434500 : b < 50434500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s57 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s58 b hb (by omega) (by omega)
          else
            if h_50435500 : b < 50435500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s59 b hb (by omega) (by omega)
            else
              if h_50436000 : b < 50436000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s60 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s61 b hb (by omega) (by omega)
      else
        if h_50439500 : b < 50439500 then
          if h_50438000 : b < 50438000 then
            if h_50437000 : b < 50437000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s62 b hb (by omega) (by omega)
            else
              if h_50437500 : b < 50437500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s63 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s64 b hb (by omega) (by omega)
          else
            if h_50438500 : b < 50438500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s65 b hb (by omega) (by omega)
            else
              if h_50439000 : b < 50439000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s66 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s67 b hb (by omega) (by omega)
        else
          if h_50441000 : b < 50441000 then
            if h_50440000 : b < 50440000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s68 b hb (by omega) (by omega)
            else
              if h_50440500 : b < 50440500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s69 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s70 b hb (by omega) (by omega)
          else
            if h_50442000 : b < 50442000 then
              if h_50441500 : b < 50441500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s71 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s72 b hb (by omega) (by omega)
            else
              if h_50442500 : b < 50442500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s73 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s74 b hb (by omega) (by omega)
    else
      if h_50449000 : b < 50449000 then
        if h_50446000 : b < 50446000 then
          if h_50444500 : b < 50444500 then
            if h_50443500 : b < 50443500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s75 b hb (by omega) (by omega)
            else
              if h_50444000 : b < 50444000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s76 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s77 b hb (by omega) (by omega)
          else
            if h_50445000 : b < 50445000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s78 b hb (by omega) (by omega)
            else
              if h_50445500 : b < 50445500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s79 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s80 b hb (by omega) (by omega)
        else
          if h_50447500 : b < 50447500 then
            if h_50446500 : b < 50446500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s81 b hb (by omega) (by omega)
            else
              if h_50447000 : b < 50447000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s82 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s83 b hb (by omega) (by omega)
          else
            if h_50448000 : b < 50448000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s84 b hb (by omega) (by omega)
            else
              if h_50448500 : b < 50448500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s85 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s86 b hb (by omega) (by omega)
      else
        if h_50452000 : b < 50452000 then
          if h_50450500 : b < 50450500 then
            if h_50449500 : b < 50449500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s87 b hb (by omega) (by omega)
            else
              if h_50450000 : b < 50450000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s88 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s89 b hb (by omega) (by omega)
          else
            if h_50451000 : b < 50451000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s90 b hb (by omega) (by omega)
            else
              if h_50451500 : b < 50451500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s91 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s92 b hb (by omega) (by omega)
        else
          if h_50453500 : b < 50453500 then
            if h_50452500 : b < 50452500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s93 b hb (by omega) (by omega)
            else
              if h_50453000 : b < 50453000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s94 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s95 b hb (by omega) (by omega)
          else
            if h_50454500 : b < 50454500 then
              if h_50454000 : b < 50454000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s96 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s97 b hb (by omega) (by omega)
            else
              if h_50455000 : b < 50455000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s98 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s99 b hb (by omega) (by omega)
