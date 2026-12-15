-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:08:20.695351+00:00
-- url     : https://prove2.me/submissions/29b37edf-8e74-4062-a021-d3d4dd4cc17d

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_a6.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s01
import Theorems.hex_03.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s02
import Theorems.hex_1d.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s03
import Theorems.hex_1f.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s04
import Theorems.hex_5e.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s05
import Theorems.hex_87.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s06
import Theorems.hex_cc.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s07
import Theorems.hex_7f.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s08
import Theorems.hex_4e.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s09
import Theorems.hex_99.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s10
import Theorems.hex_f1.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s11
import Theorems.hex_4c.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s12
import Theorems.hex_a0.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s13
import Theorems.hex_dc.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s14
import Theorems.hex_42.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s15
import Theorems.hex_0d.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s16
import Theorems.hex_d6.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s17
import Theorems.hex_d4.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s18
import Theorems.hex_e9.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s19
import Theorems.hex_3d.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s20
import Theorems.hex_d1.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s21
import Theorems.hex_f2.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s22
import Theorems.hex_0a.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s23
import Theorems.hex_e6.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s24
import Theorems.hex_91.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s25
import Theorems.hex_81.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s26
import Theorems.hex_d0.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s27
import Theorems.hex_e1.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s28
import Theorems.hex_04.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s29
import Theorems.hex_ea.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s30
import Theorems.hex_7a.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s31
import Theorems.hex_15.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s32
import Theorems.hex_d2.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s33
import Theorems.hex_60.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s34
import Theorems.hex_b4.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s35
import Theorems.hex_f2.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s36
import Theorems.hex_65.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s37
import Theorems.hex_ad.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s38
import Theorems.hex_37.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s39
import Theorems.hex_d5.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s40
import Theorems.hex_f3.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s41
import Theorems.hex_f1.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s42
import Theorems.hex_ac.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s43
import Theorems.hex_4a.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s44
import Theorems.hex_04.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s45
import Theorems.hex_60.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s46
import Theorems.hex_7c.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s47
import Theorems.hex_92.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s48
import Theorems.hex_11.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s49
import Theorems.hex_f6.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s50
import Theorems.hex_e1.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s51
import Theorems.hex_9d.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s52
import Theorems.hex_c1.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s53
import Theorems.hex_70.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s54
import Theorems.hex_57.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s55
import Theorems.hex_a4.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s56
import Theorems.hex_8c.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s57
import Theorems.hex_ec.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s58
import Theorems.hex_bd.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s59
import Theorems.hex_43.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s60
import Theorems.hex_52.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s61
import Theorems.hex_4f.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s62
import Theorems.hex_6a.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s63
import Theorems.hex_83.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s64
import Theorems.hex_26.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s65
import Theorems.hex_c2.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s66
import Theorems.hex_25.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s67
import Theorems.hex_38.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s68
import Theorems.hex_43.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s69
import Theorems.hex_f5.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s70
import Theorems.hex_aa.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s71
import Theorems.hex_ad.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s72
import Theorems.hex_c3.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s73
import Theorems.hex_ac.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s74
import Theorems.hex_88.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s75
import Theorems.hex_43.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s76
import Theorems.hex_8d.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s77
import Theorems.hex_ba.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s78
import Theorems.hex_d0.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s79
import Theorems.hex_8f.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s80

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51400000 <= b) (hhi : b < 51440000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51420000 : b < 51420000 then
    if h_51410000 : b < 51410000 then
      if h_51405000 : b < 51405000 then
        if h_51402500 : b < 51402500 then
          if h_51401000 : b < 51401000 then
            if h_51400500 : b < 51400500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s01 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s02 b hb (by omega) (by omega)
          else
            if h_51401500 : b < 51401500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s03 b hb (by omega) (by omega)
            else
              if h_51402000 : b < 51402000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s04 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s05 b hb (by omega) (by omega)
        else
          if h_51403500 : b < 51403500 then
            if h_51403000 : b < 51403000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s06 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s07 b hb (by omega) (by omega)
          else
            if h_51404000 : b < 51404000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s08 b hb (by omega) (by omega)
            else
              if h_51404500 : b < 51404500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s09 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s10 b hb (by omega) (by omega)
      else
        if h_51407500 : b < 51407500 then
          if h_51406000 : b < 51406000 then
            if h_51405500 : b < 51405500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s11 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s12 b hb (by omega) (by omega)
          else
            if h_51406500 : b < 51406500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s13 b hb (by omega) (by omega)
            else
              if h_51407000 : b < 51407000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s14 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s15 b hb (by omega) (by omega)
        else
          if h_51408500 : b < 51408500 then
            if h_51408000 : b < 51408000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s16 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s17 b hb (by omega) (by omega)
          else
            if h_51409000 : b < 51409000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s18 b hb (by omega) (by omega)
            else
              if h_51409500 : b < 51409500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s19 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s20 b hb (by omega) (by omega)
    else
      if h_51415000 : b < 51415000 then
        if h_51412500 : b < 51412500 then
          if h_51411000 : b < 51411000 then
            if h_51410500 : b < 51410500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s21 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s22 b hb (by omega) (by omega)
          else
            if h_51411500 : b < 51411500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s23 b hb (by omega) (by omega)
            else
              if h_51412000 : b < 51412000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s24 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s25 b hb (by omega) (by omega)
        else
          if h_51413500 : b < 51413500 then
            if h_51413000 : b < 51413000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s26 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s27 b hb (by omega) (by omega)
          else
            if h_51414000 : b < 51414000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s28 b hb (by omega) (by omega)
            else
              if h_51414500 : b < 51414500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s29 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s30 b hb (by omega) (by omega)
      else
        if h_51417500 : b < 51417500 then
          if h_51416000 : b < 51416000 then
            if h_51415500 : b < 51415500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s31 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s32 b hb (by omega) (by omega)
          else
            if h_51416500 : b < 51416500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s33 b hb (by omega) (by omega)
            else
              if h_51417000 : b < 51417000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s34 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s35 b hb (by omega) (by omega)
        else
          if h_51418500 : b < 51418500 then
            if h_51418000 : b < 51418000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s36 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s37 b hb (by omega) (by omega)
          else
            if h_51419000 : b < 51419000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s38 b hb (by omega) (by omega)
            else
              if h_51419500 : b < 51419500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s39 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s40 b hb (by omega) (by omega)
  else
    if h_51430000 : b < 51430000 then
      if h_51425000 : b < 51425000 then
        if h_51422500 : b < 51422500 then
          if h_51421000 : b < 51421000 then
            if h_51420500 : b < 51420500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s41 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s42 b hb (by omega) (by omega)
          else
            if h_51421500 : b < 51421500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s43 b hb (by omega) (by omega)
            else
              if h_51422000 : b < 51422000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s44 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s45 b hb (by omega) (by omega)
        else
          if h_51423500 : b < 51423500 then
            if h_51423000 : b < 51423000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s46 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s47 b hb (by omega) (by omega)
          else
            if h_51424000 : b < 51424000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s48 b hb (by omega) (by omega)
            else
              if h_51424500 : b < 51424500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s49 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s50 b hb (by omega) (by omega)
      else
        if h_51427500 : b < 51427500 then
          if h_51426000 : b < 51426000 then
            if h_51425500 : b < 51425500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s51 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s52 b hb (by omega) (by omega)
          else
            if h_51426500 : b < 51426500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s53 b hb (by omega) (by omega)
            else
              if h_51427000 : b < 51427000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s54 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s55 b hb (by omega) (by omega)
        else
          if h_51428500 : b < 51428500 then
            if h_51428000 : b < 51428000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s56 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s57 b hb (by omega) (by omega)
          else
            if h_51429000 : b < 51429000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s58 b hb (by omega) (by omega)
            else
              if h_51429500 : b < 51429500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s59 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s60 b hb (by omega) (by omega)
    else
      if h_51435000 : b < 51435000 then
        if h_51432500 : b < 51432500 then
          if h_51431000 : b < 51431000 then
            if h_51430500 : b < 51430500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s61 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s62 b hb (by omega) (by omega)
          else
            if h_51431500 : b < 51431500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s63 b hb (by omega) (by omega)
            else
              if h_51432000 : b < 51432000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s64 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s65 b hb (by omega) (by omega)
        else
          if h_51433500 : b < 51433500 then
            if h_51433000 : b < 51433000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s66 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s67 b hb (by omega) (by omega)
          else
            if h_51434000 : b < 51434000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s68 b hb (by omega) (by omega)
            else
              if h_51434500 : b < 51434500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s69 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s70 b hb (by omega) (by omega)
      else
        if h_51437500 : b < 51437500 then
          if h_51436000 : b < 51436000 then
            if h_51435500 : b < 51435500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s71 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s72 b hb (by omega) (by omega)
          else
            if h_51436500 : b < 51436500 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s73 b hb (by omega) (by omega)
            else
              if h_51437000 : b < 51437000 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s74 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s75 b hb (by omega) (by omega)
        else
          if h_51438500 : b < 51438500 then
            if h_51438000 : b < 51438000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s76 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s77 b hb (by omega) (by omega)
          else
            if h_51439000 : b < 51439000 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s78 b hb (by omega) (by omega)
            else
              if h_51439500 : b < 51439500 then
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s79 b hb (by omega) (by omega)
              else
                exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s80 b hb (by omega) (by omega)
