-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_s23
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:19:36.169369+00:00
-- url     : https://prove2.me/submissions/41b53ec8-3077-41b9-b7c3-5c1e7418c15a

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_47.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1101
import Theorems.hex_62.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1102
import Theorems.hex_6e.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1103
import Theorems.hex_19.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1104
import Theorems.hex_17.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1105
import Theorems.hex_93.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1106
import Theorems.hex_42.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1107
import Theorems.hex_c0.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1108
import Theorems.hex_e6.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1109
import Theorems.hex_0a.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1110
import Theorems.hex_b6.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1111
import Theorems.hex_76.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1112
import Theorems.hex_f4.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1113
import Theorems.hex_96.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1114
import Theorems.hex_44.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1115
import Theorems.hex_66.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1116
import Theorems.hex_85.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1117
import Theorems.hex_a7.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1118
import Theorems.hex_99.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1119
import Theorems.hex_c5.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1120
import Theorems.hex_21.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1121
import Theorems.hex_91.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1122
import Theorems.hex_8f.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1123
import Theorems.hex_10.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1124
import Theorems.hex_f1.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1125
import Theorems.hex_71.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1126
import Theorems.hex_a2.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1127
import Theorems.hex_1d.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1128
import Theorems.hex_6b.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1129
import Theorems.hex_fd.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1130
import Theorems.hex_78.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1131
import Theorems.hex_09.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1132
import Theorems.hex_2b.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1133
import Theorems.hex_56.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1134
import Theorems.hex_f4.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1135
import Theorems.hex_64.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1136
import Theorems.hex_7d.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1137
import Theorems.hex_9b.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1138
import Theorems.hex_e0.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1139
import Theorems.hex_fb.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1140
import Theorems.hex_f1.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1141
import Theorems.hex_18.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1142
import Theorems.hex_a5.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1143
import Theorems.hex_d3.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1144
import Theorems.hex_22.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1145
import Theorems.hex_61.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1146
import Theorems.hex_4b.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1147
import Theorems.hex_e2.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1148
import Theorems.hex_e3.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1149
import Theorems.hex_44.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1150

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50466500 <= b) (hhi : b < 50467000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50466750 : b < 50466750 then
    if h_50466620 : b < 50466620 then
      if h_50466560 : b < 50466560 then
        if h_50466530 : b < 50466530 then
          if h_50466510 : b < 50466510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1101 b hb (by omega) (by omega)
          else
            if h_50466520 : b < 50466520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1102 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1103 b hb (by omega) (by omega)
        else
          if h_50466540 : b < 50466540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1104 b hb (by omega) (by omega)
          else
            if h_50466550 : b < 50466550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1105 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1106 b hb (by omega) (by omega)
      else
        if h_50466590 : b < 50466590 then
          if h_50466570 : b < 50466570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1107 b hb (by omega) (by omega)
          else
            if h_50466580 : b < 50466580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1108 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1109 b hb (by omega) (by omega)
        else
          if h_50466600 : b < 50466600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1110 b hb (by omega) (by omega)
          else
            if h_50466610 : b < 50466610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1111 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1112 b hb (by omega) (by omega)
    else
      if h_50466680 : b < 50466680 then
        if h_50466650 : b < 50466650 then
          if h_50466630 : b < 50466630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1113 b hb (by omega) (by omega)
          else
            if h_50466640 : b < 50466640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1114 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1115 b hb (by omega) (by omega)
        else
          if h_50466660 : b < 50466660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1116 b hb (by omega) (by omega)
          else
            if h_50466670 : b < 50466670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1117 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1118 b hb (by omega) (by omega)
      else
        if h_50466710 : b < 50466710 then
          if h_50466690 : b < 50466690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1119 b hb (by omega) (by omega)
          else
            if h_50466700 : b < 50466700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1120 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1121 b hb (by omega) (by omega)
        else
          if h_50466730 : b < 50466730 then
            if h_50466720 : b < 50466720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1122 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1123 b hb (by omega) (by omega)
          else
            if h_50466740 : b < 50466740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1124 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1125 b hb (by omega) (by omega)
  else
    if h_50466870 : b < 50466870 then
      if h_50466810 : b < 50466810 then
        if h_50466780 : b < 50466780 then
          if h_50466760 : b < 50466760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1126 b hb (by omega) (by omega)
          else
            if h_50466770 : b < 50466770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1127 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1128 b hb (by omega) (by omega)
        else
          if h_50466790 : b < 50466790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1129 b hb (by omega) (by omega)
          else
            if h_50466800 : b < 50466800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1130 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1131 b hb (by omega) (by omega)
      else
        if h_50466840 : b < 50466840 then
          if h_50466820 : b < 50466820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1132 b hb (by omega) (by omega)
          else
            if h_50466830 : b < 50466830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1133 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1134 b hb (by omega) (by omega)
        else
          if h_50466850 : b < 50466850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1135 b hb (by omega) (by omega)
          else
            if h_50466860 : b < 50466860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1136 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1137 b hb (by omega) (by omega)
    else
      if h_50466930 : b < 50466930 then
        if h_50466900 : b < 50466900 then
          if h_50466880 : b < 50466880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1138 b hb (by omega) (by omega)
          else
            if h_50466890 : b < 50466890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1139 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1140 b hb (by omega) (by omega)
        else
          if h_50466910 : b < 50466910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1141 b hb (by omega) (by omega)
          else
            if h_50466920 : b < 50466920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1142 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1143 b hb (by omega) (by omega)
      else
        if h_50466960 : b < 50466960 then
          if h_50466940 : b < 50466940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1144 b hb (by omega) (by omega)
          else
            if h_50466950 : b < 50466950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1145 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1146 b hb (by omega) (by omega)
        else
          if h_50466980 : b < 50466980 then
            if h_50466970 : b < 50466970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1147 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1148 b hb (by omega) (by omega)
          else
            if h_50466990 : b < 50466990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1149 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1150 b hb (by omega) (by omega)
