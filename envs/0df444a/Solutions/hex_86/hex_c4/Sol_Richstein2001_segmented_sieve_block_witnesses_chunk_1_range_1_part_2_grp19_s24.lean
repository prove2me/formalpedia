-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s24
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-14T03:51:24.833379+00:00
-- url     : https://prove2.me/submissions/f090785e-1e69-4513-aded-e2946af6c3b2

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_c7.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1151
import Theorems.hex_c3.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1152
import Theorems.hex_e8.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1153
import Theorems.hex_fb.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1154
import Theorems.hex_30.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1155
import Theorems.hex_c3.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1156
import Theorems.hex_01.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1157
import Theorems.hex_ad.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1158
import Theorems.hex_1f.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1159
import Theorems.hex_fe.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1160
import Theorems.hex_a5.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1161
import Theorems.hex_b4.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1162
import Theorems.hex_1a.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1163
import Theorems.hex_41.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1164
import Theorems.hex_3a.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1165
import Theorems.hex_b0.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1166
import Theorems.hex_06.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1167
import Theorems.hex_fc.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1168
import Theorems.hex_10.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1169
import Theorems.hex_ed.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1170
import Theorems.hex_df.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1171
import Theorems.hex_cf.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1172
import Theorems.hex_af.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1173
import Theorems.hex_2f.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1174
import Theorems.hex_ae.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1175
import Theorems.hex_78.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1176
import Theorems.hex_01.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1177
import Theorems.hex_af.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1178
import Theorems.hex_6b.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1179
import Theorems.hex_58.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1180
import Theorems.hex_a3.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1181
import Theorems.hex_19.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1182
import Theorems.hex_d8.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1183
import Theorems.hex_2f.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1184
import Theorems.hex_e3.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1185
import Theorems.hex_d6.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1186
import Theorems.hex_5d.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1187
import Theorems.hex_03.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1188
import Theorems.hex_16.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1189
import Theorems.hex_9f.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1190
import Theorems.hex_ba.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1191
import Theorems.hex_9a.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1192
import Theorems.hex_14.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1193
import Theorems.hex_52.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1194
import Theorems.hex_0d.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1195
import Theorems.hex_a6.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1196
import Theorems.hex_84.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1197
import Theorems.hex_01.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1198
import Theorems.hex_a4.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1199
import Theorems.hex_dc.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1200

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s24` (blocks [51731500, 51732000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51731500 <= b) (hhi : b < 51732000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51731750 with h24 | h24
  · rcases Nat.lt_or_ge b 51731630 with h12 | h12
    · rcases Nat.lt_or_ge b 51731570 with h6 | h6
      · rcases Nat.lt_or_ge b 51731540 with h3 | h3
        · rcases Nat.lt_or_ge b 51731520 with h1 | h1
          · rcases Nat.lt_or_ge b 51731510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1151 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1152 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51731530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1153 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1154 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51731560 with h5 | h5
          · rcases Nat.lt_or_ge b 51731550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1155 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1156 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1157 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51731600 with h9 | h9
        · rcases Nat.lt_or_ge b 51731590 with h8 | h8
          · rcases Nat.lt_or_ge b 51731580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1158 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1159 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1160 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51731620 with h11 | h11
          · rcases Nat.lt_or_ge b 51731610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1161 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1162 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1163 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51731690 with h18 | h18
      · rcases Nat.lt_or_ge b 51731660 with h15 | h15
        · rcases Nat.lt_or_ge b 51731650 with h14 | h14
          · rcases Nat.lt_or_ge b 51731640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1164 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1165 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1166 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51731680 with h17 | h17
          · rcases Nat.lt_or_ge b 51731670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1167 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1168 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1169 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51731720 with h21 | h21
        · rcases Nat.lt_or_ge b 51731710 with h20 | h20
          · rcases Nat.lt_or_ge b 51731700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1170 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1171 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1172 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51731740 with h23 | h23
          · rcases Nat.lt_or_ge b 51731730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1173 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1174 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1175 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51731880 with h37 | h37
    · rcases Nat.lt_or_ge b 51731820 with h31 | h31
      · rcases Nat.lt_or_ge b 51731790 with h28 | h28
        · rcases Nat.lt_or_ge b 51731770 with h26 | h26
          · rcases Nat.lt_or_ge b 51731760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1176 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1177 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51731780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1178 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1179 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51731810 with h30 | h30
          · rcases Nat.lt_or_ge b 51731800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1180 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1181 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1182 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51731850 with h34 | h34
        · rcases Nat.lt_or_ge b 51731840 with h33 | h33
          · rcases Nat.lt_or_ge b 51731830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1183 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1184 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1185 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51731870 with h36 | h36
          · rcases Nat.lt_or_ge b 51731860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1186 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1187 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1188 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51731940 with h43 | h43
      · rcases Nat.lt_or_ge b 51731910 with h40 | h40
        · rcases Nat.lt_or_ge b 51731900 with h39 | h39
          · rcases Nat.lt_or_ge b 51731890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1189 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1190 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1191 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51731930 with h42 | h42
          · rcases Nat.lt_or_ge b 51731920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1192 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1193 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1194 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51731970 with h46 | h46
        · rcases Nat.lt_or_ge b 51731960 with h45 | h45
          · rcases Nat.lt_or_ge b 51731950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1195 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1196 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1197 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51731990 with h48 | h48
          · rcases Nat.lt_or_ge b 51731980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1198 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1199 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k1200 b hb (by omega) (by omega)
