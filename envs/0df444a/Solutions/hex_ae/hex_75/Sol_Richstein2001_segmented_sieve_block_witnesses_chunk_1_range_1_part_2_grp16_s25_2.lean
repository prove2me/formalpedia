-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s25
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:37:05.360165+00:00
-- url     : https://prove2.me/submissions/10df8cbf-d8d0-4dca-b8f8-7d1ebe038efa

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_20.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1201
import Theorems.hex_97.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1202
import Theorems.hex_ab.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1203
import Theorems.hex_73.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1204
import Theorems.hex_8e.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1205
import Theorems.hex_17.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1206
import Theorems.hex_66.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1207
import Theorems.hex_5c.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1208
import Theorems.hex_15.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1209
import Theorems.hex_7e.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1210
import Theorems.hex_dd.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1211
import Theorems.hex_ac.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1212
import Theorems.hex_37.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1213
import Theorems.hex_27.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1214
import Theorems.hex_e9.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1215
import Theorems.hex_7f.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1216
import Theorems.hex_14.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1217
import Theorems.hex_24.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1218
import Theorems.hex_9a.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1219
import Theorems.hex_8f.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1220
import Theorems.hex_21.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1221
import Theorems.hex_f4.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1222
import Theorems.hex_32.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1223
import Theorems.hex_66.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1224
import Theorems.hex_5d.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1225
import Theorems.hex_67.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1226
import Theorems.hex_42.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1227
import Theorems.hex_84.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1228
import Theorems.hex_3f.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1229
import Theorems.hex_6f.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1230
import Theorems.hex_b2.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1231
import Theorems.hex_93.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1232
import Theorems.hex_6c.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1233
import Theorems.hex_a6.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1234
import Theorems.hex_02.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1235
import Theorems.hex_54.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1236
import Theorems.hex_6d.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1237
import Theorems.hex_13.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1238
import Theorems.hex_21.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1239
import Theorems.hex_44.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1240
import Theorems.hex_70.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1241
import Theorems.hex_b6.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1242
import Theorems.hex_93.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1243
import Theorems.hex_59.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1244
import Theorems.hex_3a.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1245
import Theorems.hex_4d.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1246
import Theorems.hex_db.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1247
import Theorems.hex_3c.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1248
import Theorems.hex_86.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1249
import Theorems.hex_59.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1250

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51612000 <= b) (hhi : b < 51612500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51612250 : b < 51612250 then
    if h_51612120 : b < 51612120 then
      if h_51612060 : b < 51612060 then
        if h_51612030 : b < 51612030 then
          if h_51612010 : b < 51612010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1201 b hb (by omega) (by omega)
          else
            if h_51612020 : b < 51612020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1202 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1203 b hb (by omega) (by omega)
        else
          if h_51612040 : b < 51612040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1204 b hb (by omega) (by omega)
          else
            if h_51612050 : b < 51612050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1205 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1206 b hb (by omega) (by omega)
      else
        if h_51612090 : b < 51612090 then
          if h_51612070 : b < 51612070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1207 b hb (by omega) (by omega)
          else
            if h_51612080 : b < 51612080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1208 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1209 b hb (by omega) (by omega)
        else
          if h_51612100 : b < 51612100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1210 b hb (by omega) (by omega)
          else
            if h_51612110 : b < 51612110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1211 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1212 b hb (by omega) (by omega)
    else
      if h_51612180 : b < 51612180 then
        if h_51612150 : b < 51612150 then
          if h_51612130 : b < 51612130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1213 b hb (by omega) (by omega)
          else
            if h_51612140 : b < 51612140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1214 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1215 b hb (by omega) (by omega)
        else
          if h_51612160 : b < 51612160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1216 b hb (by omega) (by omega)
          else
            if h_51612170 : b < 51612170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1217 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1218 b hb (by omega) (by omega)
      else
        if h_51612210 : b < 51612210 then
          if h_51612190 : b < 51612190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1219 b hb (by omega) (by omega)
          else
            if h_51612200 : b < 51612200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1220 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1221 b hb (by omega) (by omega)
        else
          if h_51612230 : b < 51612230 then
            if h_51612220 : b < 51612220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1222 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1223 b hb (by omega) (by omega)
          else
            if h_51612240 : b < 51612240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1224 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1225 b hb (by omega) (by omega)
  else
    if h_51612370 : b < 51612370 then
      if h_51612310 : b < 51612310 then
        if h_51612280 : b < 51612280 then
          if h_51612260 : b < 51612260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1226 b hb (by omega) (by omega)
          else
            if h_51612270 : b < 51612270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1227 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1228 b hb (by omega) (by omega)
        else
          if h_51612290 : b < 51612290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1229 b hb (by omega) (by omega)
          else
            if h_51612300 : b < 51612300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1230 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1231 b hb (by omega) (by omega)
      else
        if h_51612340 : b < 51612340 then
          if h_51612320 : b < 51612320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1232 b hb (by omega) (by omega)
          else
            if h_51612330 : b < 51612330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1233 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1234 b hb (by omega) (by omega)
        else
          if h_51612350 : b < 51612350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1235 b hb (by omega) (by omega)
          else
            if h_51612360 : b < 51612360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1236 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1237 b hb (by omega) (by omega)
    else
      if h_51612430 : b < 51612430 then
        if h_51612400 : b < 51612400 then
          if h_51612380 : b < 51612380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1238 b hb (by omega) (by omega)
          else
            if h_51612390 : b < 51612390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1239 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1240 b hb (by omega) (by omega)
        else
          if h_51612410 : b < 51612410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1241 b hb (by omega) (by omega)
          else
            if h_51612420 : b < 51612420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1242 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1243 b hb (by omega) (by omega)
      else
        if h_51612460 : b < 51612460 then
          if h_51612440 : b < 51612440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1244 b hb (by omega) (by omega)
          else
            if h_51612450 : b < 51612450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1245 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1246 b hb (by omega) (by omega)
        else
          if h_51612480 : b < 51612480 then
            if h_51612470 : b < 51612470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1247 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1248 b hb (by omega) (by omega)
          else
            if h_51612490 : b < 51612490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1249 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k1250 b hb (by omega) (by omega)
