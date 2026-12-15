-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s26
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:07:17.175052+00:00
-- url     : https://prove2.me/submissions/3391a025-f617-44ae-8c85-481058b22b8f

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_98.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1251
import Theorems.hex_5c.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1252
import Theorems.hex_06.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1253
import Theorems.hex_57.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1254
import Theorems.hex_0f.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1255
import Theorems.hex_11.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1256
import Theorems.hex_18.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1257
import Theorems.hex_fc.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1258
import Theorems.hex_51.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1259
import Theorems.hex_cf.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1260
import Theorems.hex_56.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1261
import Theorems.hex_10.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1262
import Theorems.hex_47.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1263
import Theorems.hex_7b.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1264
import Theorems.hex_71.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1265
import Theorems.hex_11.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1266
import Theorems.hex_fb.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1267
import Theorems.hex_ac.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1268
import Theorems.hex_c6.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1269
import Theorems.hex_fe.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1270
import Theorems.hex_92.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1271
import Theorems.hex_53.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1272
import Theorems.hex_f3.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1273
import Theorems.hex_b1.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1274
import Theorems.hex_fd.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1275
import Theorems.hex_d5.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1276
import Theorems.hex_cf.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1277
import Theorems.hex_4c.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1278
import Theorems.hex_1f.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1279
import Theorems.hex_36.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1280
import Theorems.hex_36.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1281
import Theorems.hex_b6.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1282
import Theorems.hex_bb.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1283
import Theorems.hex_79.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1284
import Theorems.hex_c6.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1285
import Theorems.hex_55.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1286
import Theorems.hex_71.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1287
import Theorems.hex_e8.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1288
import Theorems.hex_ee.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1289
import Theorems.hex_af.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1290
import Theorems.hex_59.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1291
import Theorems.hex_39.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1292
import Theorems.hex_19.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1293
import Theorems.hex_04.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1294
import Theorems.hex_98.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1295
import Theorems.hex_fb.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1296
import Theorems.hex_ab.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1297
import Theorems.hex_50.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1298
import Theorems.hex_4f.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1299
import Theorems.hex_28.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1300

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51932500 <= b) (hhi : b < 51933000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51932750 : b < 51932750 then
    if h_51932620 : b < 51932620 then
      if h_51932560 : b < 51932560 then
        if h_51932530 : b < 51932530 then
          if h_51932510 : b < 51932510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1251 b hb (by omega) (by omega)
          else
            if h_51932520 : b < 51932520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1252 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1253 b hb (by omega) (by omega)
        else
          if h_51932540 : b < 51932540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1254 b hb (by omega) (by omega)
          else
            if h_51932550 : b < 51932550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1255 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1256 b hb (by omega) (by omega)
      else
        if h_51932590 : b < 51932590 then
          if h_51932570 : b < 51932570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1257 b hb (by omega) (by omega)
          else
            if h_51932580 : b < 51932580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1258 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1259 b hb (by omega) (by omega)
        else
          if h_51932600 : b < 51932600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1260 b hb (by omega) (by omega)
          else
            if h_51932610 : b < 51932610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1261 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1262 b hb (by omega) (by omega)
    else
      if h_51932680 : b < 51932680 then
        if h_51932650 : b < 51932650 then
          if h_51932630 : b < 51932630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1263 b hb (by omega) (by omega)
          else
            if h_51932640 : b < 51932640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1264 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1265 b hb (by omega) (by omega)
        else
          if h_51932660 : b < 51932660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1266 b hb (by omega) (by omega)
          else
            if h_51932670 : b < 51932670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1267 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1268 b hb (by omega) (by omega)
      else
        if h_51932710 : b < 51932710 then
          if h_51932690 : b < 51932690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1269 b hb (by omega) (by omega)
          else
            if h_51932700 : b < 51932700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1270 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1271 b hb (by omega) (by omega)
        else
          if h_51932730 : b < 51932730 then
            if h_51932720 : b < 51932720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1272 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1273 b hb (by omega) (by omega)
          else
            if h_51932740 : b < 51932740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1274 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1275 b hb (by omega) (by omega)
  else
    if h_51932870 : b < 51932870 then
      if h_51932810 : b < 51932810 then
        if h_51932780 : b < 51932780 then
          if h_51932760 : b < 51932760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1276 b hb (by omega) (by omega)
          else
            if h_51932770 : b < 51932770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1277 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1278 b hb (by omega) (by omega)
        else
          if h_51932790 : b < 51932790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1279 b hb (by omega) (by omega)
          else
            if h_51932800 : b < 51932800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1280 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1281 b hb (by omega) (by omega)
      else
        if h_51932840 : b < 51932840 then
          if h_51932820 : b < 51932820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1282 b hb (by omega) (by omega)
          else
            if h_51932830 : b < 51932830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1283 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1284 b hb (by omega) (by omega)
        else
          if h_51932850 : b < 51932850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1285 b hb (by omega) (by omega)
          else
            if h_51932860 : b < 51932860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1286 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1287 b hb (by omega) (by omega)
    else
      if h_51932930 : b < 51932930 then
        if h_51932900 : b < 51932900 then
          if h_51932880 : b < 51932880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1288 b hb (by omega) (by omega)
          else
            if h_51932890 : b < 51932890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1289 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1290 b hb (by omega) (by omega)
        else
          if h_51932910 : b < 51932910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1291 b hb (by omega) (by omega)
          else
            if h_51932920 : b < 51932920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1292 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1293 b hb (by omega) (by omega)
      else
        if h_51932960 : b < 51932960 then
          if h_51932940 : b < 51932940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1294 b hb (by omega) (by omega)
          else
            if h_51932950 : b < 51932950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1295 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1296 b hb (by omega) (by omega)
        else
          if h_51932980 : b < 51932980 then
            if h_51932970 : b < 51932970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1297 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1298 b hb (by omega) (by omega)
          else
            if h_51932990 : b < 51932990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1299 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k1300 b hb (by omega) (by omega)
