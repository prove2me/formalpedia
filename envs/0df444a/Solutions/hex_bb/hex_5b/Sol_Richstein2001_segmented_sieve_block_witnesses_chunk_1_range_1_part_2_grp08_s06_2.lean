-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_s06
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:10:20.760705+00:00
-- url     : https://prove2.me/submissions/e6812218-60a2-4b13-b25c-f83531e4ceb2

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_fa.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0251
import Theorems.hex_71.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0252
import Theorems.hex_a8.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0253
import Theorems.hex_af.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0254
import Theorems.hex_98.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0255
import Theorems.hex_c5.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0256
import Theorems.hex_c5.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0257
import Theorems.hex_58.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0258
import Theorems.hex_c6.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0259
import Theorems.hex_49.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0260
import Theorems.hex_e5.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0261
import Theorems.hex_4f.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0262
import Theorems.hex_2d.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0263
import Theorems.hex_24.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0264
import Theorems.hex_5d.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0265
import Theorems.hex_3a.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0266
import Theorems.hex_c0.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0267
import Theorems.hex_a9.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0268
import Theorems.hex_7d.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0269
import Theorems.hex_e0.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0270
import Theorems.hex_bb.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0271
import Theorems.hex_d4.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0272
import Theorems.hex_82.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0273
import Theorems.hex_9b.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0274
import Theorems.hex_8a.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0275
import Theorems.hex_a8.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0276
import Theorems.hex_7c.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0277
import Theorems.hex_09.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0278
import Theorems.hex_c5.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0279
import Theorems.hex_aa.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0280
import Theorems.hex_bb.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0281
import Theorems.hex_59.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0282
import Theorems.hex_10.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0283
import Theorems.hex_32.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0284
import Theorems.hex_b9.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0285
import Theorems.hex_c9.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0286
import Theorems.hex_d2.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0287
import Theorems.hex_c9.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0288
import Theorems.hex_b3.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0289
import Theorems.hex_cf.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0290
import Theorems.hex_b7.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0291
import Theorems.hex_c5.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0292
import Theorems.hex_bc.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0293
import Theorems.hex_30.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0294
import Theorems.hex_38.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0295
import Theorems.hex_a6.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0296
import Theorems.hex_0a.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0297
import Theorems.hex_ba.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0298
import Theorems.hex_c0.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0299
import Theorems.hex_17.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0300

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51282500 <= b) (hhi : b < 51283000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51282750 : b < 51282750 then
    if h_51282620 : b < 51282620 then
      if h_51282560 : b < 51282560 then
        if h_51282530 : b < 51282530 then
          if h_51282510 : b < 51282510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0251 b hb (by omega) (by omega)
          else
            if h_51282520 : b < 51282520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0252 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0253 b hb (by omega) (by omega)
        else
          if h_51282540 : b < 51282540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0254 b hb (by omega) (by omega)
          else
            if h_51282550 : b < 51282550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0255 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0256 b hb (by omega) (by omega)
      else
        if h_51282590 : b < 51282590 then
          if h_51282570 : b < 51282570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0257 b hb (by omega) (by omega)
          else
            if h_51282580 : b < 51282580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0258 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0259 b hb (by omega) (by omega)
        else
          if h_51282600 : b < 51282600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0260 b hb (by omega) (by omega)
          else
            if h_51282610 : b < 51282610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0261 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0262 b hb (by omega) (by omega)
    else
      if h_51282680 : b < 51282680 then
        if h_51282650 : b < 51282650 then
          if h_51282630 : b < 51282630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0263 b hb (by omega) (by omega)
          else
            if h_51282640 : b < 51282640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0264 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0265 b hb (by omega) (by omega)
        else
          if h_51282660 : b < 51282660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0266 b hb (by omega) (by omega)
          else
            if h_51282670 : b < 51282670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0267 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0268 b hb (by omega) (by omega)
      else
        if h_51282710 : b < 51282710 then
          if h_51282690 : b < 51282690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0269 b hb (by omega) (by omega)
          else
            if h_51282700 : b < 51282700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0270 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0271 b hb (by omega) (by omega)
        else
          if h_51282730 : b < 51282730 then
            if h_51282720 : b < 51282720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0272 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0273 b hb (by omega) (by omega)
          else
            if h_51282740 : b < 51282740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0274 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0275 b hb (by omega) (by omega)
  else
    if h_51282870 : b < 51282870 then
      if h_51282810 : b < 51282810 then
        if h_51282780 : b < 51282780 then
          if h_51282760 : b < 51282760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0276 b hb (by omega) (by omega)
          else
            if h_51282770 : b < 51282770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0277 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0278 b hb (by omega) (by omega)
        else
          if h_51282790 : b < 51282790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0279 b hb (by omega) (by omega)
          else
            if h_51282800 : b < 51282800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0280 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0281 b hb (by omega) (by omega)
      else
        if h_51282840 : b < 51282840 then
          if h_51282820 : b < 51282820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0282 b hb (by omega) (by omega)
          else
            if h_51282830 : b < 51282830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0283 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0284 b hb (by omega) (by omega)
        else
          if h_51282850 : b < 51282850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0285 b hb (by omega) (by omega)
          else
            if h_51282860 : b < 51282860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0286 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0287 b hb (by omega) (by omega)
    else
      if h_51282930 : b < 51282930 then
        if h_51282900 : b < 51282900 then
          if h_51282880 : b < 51282880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0288 b hb (by omega) (by omega)
          else
            if h_51282890 : b < 51282890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0289 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0290 b hb (by omega) (by omega)
        else
          if h_51282910 : b < 51282910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0291 b hb (by omega) (by omega)
          else
            if h_51282920 : b < 51282920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0292 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0293 b hb (by omega) (by omega)
      else
        if h_51282960 : b < 51282960 then
          if h_51282940 : b < 51282940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0294 b hb (by omega) (by omega)
          else
            if h_51282950 : b < 51282950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0295 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0296 b hb (by omega) (by omega)
        else
          if h_51282980 : b < 51282980 then
            if h_51282970 : b < 51282970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0297 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0298 b hb (by omega) (by omega)
          else
            if h_51282990 : b < 51282990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0299 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k0300 b hb (by omega) (by omega)
