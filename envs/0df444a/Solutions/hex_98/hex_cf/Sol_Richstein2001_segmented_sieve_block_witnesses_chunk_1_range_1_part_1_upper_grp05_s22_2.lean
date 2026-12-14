-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_s22
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:03:51.089905+00:00
-- url     : https://prove2.me/submissions/1a7d5e3e-d595-4de6-967b-d33536b951f9

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_1a.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1051
import Theorems.hex_bb.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1052
import Theorems.hex_df.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1053
import Theorems.hex_3d.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1054
import Theorems.hex_80.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1055
import Theorems.hex_c3.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1056
import Theorems.hex_05.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1057
import Theorems.hex_18.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1058
import Theorems.hex_4f.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1059
import Theorems.hex_ff.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1060
import Theorems.hex_d7.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1061
import Theorems.hex_c2.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1062
import Theorems.hex_dc.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1063
import Theorems.hex_4e.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1064
import Theorems.hex_65.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1065
import Theorems.hex_f2.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1066
import Theorems.hex_5c.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1067
import Theorems.hex_04.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1068
import Theorems.hex_83.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1069
import Theorems.hex_48.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1070
import Theorems.hex_1e.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1071
import Theorems.hex_8e.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1072
import Theorems.hex_b9.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1073
import Theorems.hex_cd.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1074
import Theorems.hex_e1.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1075
import Theorems.hex_dd.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1076
import Theorems.hex_9a.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1077
import Theorems.hex_ea.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1078
import Theorems.hex_9b.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1079
import Theorems.hex_f2.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1080
import Theorems.hex_2d.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1081
import Theorems.hex_11.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1082
import Theorems.hex_bc.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1083
import Theorems.hex_de.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1084
import Theorems.hex_4c.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1085
import Theorems.hex_2b.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1086
import Theorems.hex_6a.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1087
import Theorems.hex_13.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1088
import Theorems.hex_a1.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1089
import Theorems.hex_c5.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1090
import Theorems.hex_2e.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1091
import Theorems.hex_6b.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1092
import Theorems.hex_93.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1093
import Theorems.hex_fc.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1094
import Theorems.hex_ec.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1095
import Theorems.hex_8a.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1096
import Theorems.hex_66.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1097
import Theorems.hex_bb.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1098
import Theorems.hex_1c.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1099
import Theorems.hex_2e.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1100

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50218500 <= b) (hhi : b < 50219000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50218750 : b < 50218750 then
    if h_50218620 : b < 50218620 then
      if h_50218560 : b < 50218560 then
        if h_50218530 : b < 50218530 then
          if h_50218510 : b < 50218510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1051 b hb (by omega) (by omega)
          else
            if h_50218520 : b < 50218520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1052 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1053 b hb (by omega) (by omega)
        else
          if h_50218540 : b < 50218540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1054 b hb (by omega) (by omega)
          else
            if h_50218550 : b < 50218550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1055 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1056 b hb (by omega) (by omega)
      else
        if h_50218590 : b < 50218590 then
          if h_50218570 : b < 50218570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1057 b hb (by omega) (by omega)
          else
            if h_50218580 : b < 50218580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1058 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1059 b hb (by omega) (by omega)
        else
          if h_50218600 : b < 50218600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1060 b hb (by omega) (by omega)
          else
            if h_50218610 : b < 50218610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1061 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1062 b hb (by omega) (by omega)
    else
      if h_50218680 : b < 50218680 then
        if h_50218650 : b < 50218650 then
          if h_50218630 : b < 50218630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1063 b hb (by omega) (by omega)
          else
            if h_50218640 : b < 50218640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1064 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1065 b hb (by omega) (by omega)
        else
          if h_50218660 : b < 50218660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1066 b hb (by omega) (by omega)
          else
            if h_50218670 : b < 50218670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1067 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1068 b hb (by omega) (by omega)
      else
        if h_50218710 : b < 50218710 then
          if h_50218690 : b < 50218690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1069 b hb (by omega) (by omega)
          else
            if h_50218700 : b < 50218700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1070 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1071 b hb (by omega) (by omega)
        else
          if h_50218730 : b < 50218730 then
            if h_50218720 : b < 50218720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1072 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1073 b hb (by omega) (by omega)
          else
            if h_50218740 : b < 50218740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1074 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1075 b hb (by omega) (by omega)
  else
    if h_50218870 : b < 50218870 then
      if h_50218810 : b < 50218810 then
        if h_50218780 : b < 50218780 then
          if h_50218760 : b < 50218760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1076 b hb (by omega) (by omega)
          else
            if h_50218770 : b < 50218770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1077 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1078 b hb (by omega) (by omega)
        else
          if h_50218790 : b < 50218790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1079 b hb (by omega) (by omega)
          else
            if h_50218800 : b < 50218800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1080 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1081 b hb (by omega) (by omega)
      else
        if h_50218840 : b < 50218840 then
          if h_50218820 : b < 50218820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1082 b hb (by omega) (by omega)
          else
            if h_50218830 : b < 50218830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1083 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1084 b hb (by omega) (by omega)
        else
          if h_50218850 : b < 50218850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1085 b hb (by omega) (by omega)
          else
            if h_50218860 : b < 50218860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1086 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1087 b hb (by omega) (by omega)
    else
      if h_50218930 : b < 50218930 then
        if h_50218900 : b < 50218900 then
          if h_50218880 : b < 50218880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1088 b hb (by omega) (by omega)
          else
            if h_50218890 : b < 50218890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1089 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1090 b hb (by omega) (by omega)
        else
          if h_50218910 : b < 50218910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1091 b hb (by omega) (by omega)
          else
            if h_50218920 : b < 50218920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1092 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1093 b hb (by omega) (by omega)
      else
        if h_50218960 : b < 50218960 then
          if h_50218940 : b < 50218940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1094 b hb (by omega) (by omega)
          else
            if h_50218950 : b < 50218950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1095 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1096 b hb (by omega) (by omega)
        else
          if h_50218980 : b < 50218980 then
            if h_50218970 : b < 50218970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1097 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1098 b hb (by omega) (by omega)
          else
            if h_50218990 : b < 50218990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1099 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k1100 b hb (by omega) (by omega)
