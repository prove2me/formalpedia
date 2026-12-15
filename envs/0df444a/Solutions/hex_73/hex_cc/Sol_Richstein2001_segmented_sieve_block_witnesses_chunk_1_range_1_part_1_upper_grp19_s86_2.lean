-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_s86
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:55:43.635022+00:00
-- url     : https://prove2.me/submissions/82ef72ee-2131-45ca-8023-f3e13245a94e

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_09.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4251
import Theorems.hex_15.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4252
import Theorems.hex_e8.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4253
import Theorems.hex_73.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4254
import Theorems.hex_49.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4255
import Theorems.hex_9b.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4256
import Theorems.hex_93.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4257
import Theorems.hex_0b.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4258
import Theorems.hex_92.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4259
import Theorems.hex_53.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4260
import Theorems.hex_29.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4261
import Theorems.hex_78.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4262
import Theorems.hex_ef.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4263
import Theorems.hex_b0.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4264
import Theorems.hex_e4.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4265
import Theorems.hex_94.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4266
import Theorems.hex_0e.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4267
import Theorems.hex_27.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4268
import Theorems.hex_dc.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4269
import Theorems.hex_7d.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4270
import Theorems.hex_7d.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4271
import Theorems.hex_c8.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4272
import Theorems.hex_86.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4273
import Theorems.hex_da.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4274
import Theorems.hex_4c.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4275
import Theorems.hex_89.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4276
import Theorems.hex_46.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4277
import Theorems.hex_a6.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4278
import Theorems.hex_d8.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4279
import Theorems.hex_e5.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4280
import Theorems.hex_86.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4281
import Theorems.hex_85.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4282
import Theorems.hex_7b.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4283
import Theorems.hex_88.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4284
import Theorems.hex_b5.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4285
import Theorems.hex_ae.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4286
import Theorems.hex_46.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4287
import Theorems.hex_89.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4288
import Theorems.hex_04.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4289
import Theorems.hex_ac.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4290
import Theorems.hex_b3.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4291
import Theorems.hex_b7.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4292
import Theorems.hex_06.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4293
import Theorems.hex_d0.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4294
import Theorems.hex_38.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4295
import Theorems.hex_aa.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4296
import Theorems.hex_c5.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4297
import Theorems.hex_18.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4298
import Theorems.hex_7b.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4299
import Theorems.hex_15.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4300

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50943500 <= b) (hhi : b < 50944000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50943750 : b < 50943750 then
    if h_50943620 : b < 50943620 then
      if h_50943560 : b < 50943560 then
        if h_50943530 : b < 50943530 then
          if h_50943510 : b < 50943510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4251 b hb (by omega) (by omega)
          else
            if h_50943520 : b < 50943520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4252 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4253 b hb (by omega) (by omega)
        else
          if h_50943540 : b < 50943540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4254 b hb (by omega) (by omega)
          else
            if h_50943550 : b < 50943550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4255 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4256 b hb (by omega) (by omega)
      else
        if h_50943590 : b < 50943590 then
          if h_50943570 : b < 50943570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4257 b hb (by omega) (by omega)
          else
            if h_50943580 : b < 50943580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4258 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4259 b hb (by omega) (by omega)
        else
          if h_50943600 : b < 50943600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4260 b hb (by omega) (by omega)
          else
            if h_50943610 : b < 50943610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4261 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4262 b hb (by omega) (by omega)
    else
      if h_50943680 : b < 50943680 then
        if h_50943650 : b < 50943650 then
          if h_50943630 : b < 50943630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4263 b hb (by omega) (by omega)
          else
            if h_50943640 : b < 50943640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4264 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4265 b hb (by omega) (by omega)
        else
          if h_50943660 : b < 50943660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4266 b hb (by omega) (by omega)
          else
            if h_50943670 : b < 50943670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4267 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4268 b hb (by omega) (by omega)
      else
        if h_50943710 : b < 50943710 then
          if h_50943690 : b < 50943690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4269 b hb (by omega) (by omega)
          else
            if h_50943700 : b < 50943700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4270 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4271 b hb (by omega) (by omega)
        else
          if h_50943730 : b < 50943730 then
            if h_50943720 : b < 50943720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4272 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4273 b hb (by omega) (by omega)
          else
            if h_50943740 : b < 50943740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4274 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4275 b hb (by omega) (by omega)
  else
    if h_50943870 : b < 50943870 then
      if h_50943810 : b < 50943810 then
        if h_50943780 : b < 50943780 then
          if h_50943760 : b < 50943760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4276 b hb (by omega) (by omega)
          else
            if h_50943770 : b < 50943770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4277 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4278 b hb (by omega) (by omega)
        else
          if h_50943790 : b < 50943790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4279 b hb (by omega) (by omega)
          else
            if h_50943800 : b < 50943800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4280 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4281 b hb (by omega) (by omega)
      else
        if h_50943840 : b < 50943840 then
          if h_50943820 : b < 50943820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4282 b hb (by omega) (by omega)
          else
            if h_50943830 : b < 50943830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4283 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4284 b hb (by omega) (by omega)
        else
          if h_50943850 : b < 50943850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4285 b hb (by omega) (by omega)
          else
            if h_50943860 : b < 50943860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4286 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4287 b hb (by omega) (by omega)
    else
      if h_50943930 : b < 50943930 then
        if h_50943900 : b < 50943900 then
          if h_50943880 : b < 50943880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4288 b hb (by omega) (by omega)
          else
            if h_50943890 : b < 50943890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4289 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4290 b hb (by omega) (by omega)
        else
          if h_50943910 : b < 50943910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4291 b hb (by omega) (by omega)
          else
            if h_50943920 : b < 50943920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4292 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4293 b hb (by omega) (by omega)
      else
        if h_50943960 : b < 50943960 then
          if h_50943940 : b < 50943940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4294 b hb (by omega) (by omega)
          else
            if h_50943950 : b < 50943950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4295 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4296 b hb (by omega) (by omega)
        else
          if h_50943980 : b < 50943980 then
            if h_50943970 : b < 50943970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4297 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4298 b hb (by omega) (by omega)
          else
            if h_50943990 : b < 50943990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4299 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4300 b hb (by omega) (by omega)
