-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s06
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:06:17.173347+00:00
-- url     : https://prove2.me/submissions/c26d0290-10d8-4f08-9431-104e4848e5f7

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_22.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0251
import Theorems.hex_d9.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0252
import Theorems.hex_d3.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0253
import Theorems.hex_64.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0254
import Theorems.hex_61.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0255
import Theorems.hex_e1.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0256
import Theorems.hex_71.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0257
import Theorems.hex_a0.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0258
import Theorems.hex_f7.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0259
import Theorems.hex_5e.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0260
import Theorems.hex_dd.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0261
import Theorems.hex_c7.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0262
import Theorems.hex_7e.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0263
import Theorems.hex_1b.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0264
import Theorems.hex_b9.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0265
import Theorems.hex_9a.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0266
import Theorems.hex_d4.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0267
import Theorems.hex_bb.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0268
import Theorems.hex_0f.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0269
import Theorems.hex_0c.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0270
import Theorems.hex_fa.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0271
import Theorems.hex_26.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0272
import Theorems.hex_2f.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0273
import Theorems.hex_60.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0274
import Theorems.hex_b1.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0275
import Theorems.hex_f8.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0276
import Theorems.hex_ef.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0277
import Theorems.hex_38.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0278
import Theorems.hex_2f.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0279
import Theorems.hex_7b.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0280
import Theorems.hex_d8.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0281
import Theorems.hex_fd.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0282
import Theorems.hex_b5.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0283
import Theorems.hex_47.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0284
import Theorems.hex_ae.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0285
import Theorems.hex_db.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0286
import Theorems.hex_8e.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0287
import Theorems.hex_1c.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0288
import Theorems.hex_78.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0289
import Theorems.hex_c3.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0290
import Theorems.hex_cf.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0291
import Theorems.hex_9a.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0292
import Theorems.hex_d2.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0293
import Theorems.hex_9a.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0294
import Theorems.hex_e5.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0295
import Theorems.hex_63.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0296
import Theorems.hex_a2.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0297
import Theorems.hex_10.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0298
import Theorems.hex_79.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0299
import Theorems.hex_a2.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0300

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51922500 <= b) (hhi : b < 51923000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51922750 : b < 51922750 then
    if h_51922620 : b < 51922620 then
      if h_51922560 : b < 51922560 then
        if h_51922530 : b < 51922530 then
          if h_51922510 : b < 51922510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0251 b hb (by omega) (by omega)
          else
            if h_51922520 : b < 51922520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0252 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0253 b hb (by omega) (by omega)
        else
          if h_51922540 : b < 51922540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0254 b hb (by omega) (by omega)
          else
            if h_51922550 : b < 51922550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0255 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0256 b hb (by omega) (by omega)
      else
        if h_51922590 : b < 51922590 then
          if h_51922570 : b < 51922570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0257 b hb (by omega) (by omega)
          else
            if h_51922580 : b < 51922580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0258 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0259 b hb (by omega) (by omega)
        else
          if h_51922600 : b < 51922600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0260 b hb (by omega) (by omega)
          else
            if h_51922610 : b < 51922610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0261 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0262 b hb (by omega) (by omega)
    else
      if h_51922680 : b < 51922680 then
        if h_51922650 : b < 51922650 then
          if h_51922630 : b < 51922630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0263 b hb (by omega) (by omega)
          else
            if h_51922640 : b < 51922640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0264 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0265 b hb (by omega) (by omega)
        else
          if h_51922660 : b < 51922660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0266 b hb (by omega) (by omega)
          else
            if h_51922670 : b < 51922670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0267 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0268 b hb (by omega) (by omega)
      else
        if h_51922710 : b < 51922710 then
          if h_51922690 : b < 51922690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0269 b hb (by omega) (by omega)
          else
            if h_51922700 : b < 51922700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0270 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0271 b hb (by omega) (by omega)
        else
          if h_51922730 : b < 51922730 then
            if h_51922720 : b < 51922720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0272 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0273 b hb (by omega) (by omega)
          else
            if h_51922740 : b < 51922740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0274 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0275 b hb (by omega) (by omega)
  else
    if h_51922870 : b < 51922870 then
      if h_51922810 : b < 51922810 then
        if h_51922780 : b < 51922780 then
          if h_51922760 : b < 51922760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0276 b hb (by omega) (by omega)
          else
            if h_51922770 : b < 51922770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0277 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0278 b hb (by omega) (by omega)
        else
          if h_51922790 : b < 51922790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0279 b hb (by omega) (by omega)
          else
            if h_51922800 : b < 51922800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0280 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0281 b hb (by omega) (by omega)
      else
        if h_51922840 : b < 51922840 then
          if h_51922820 : b < 51922820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0282 b hb (by omega) (by omega)
          else
            if h_51922830 : b < 51922830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0283 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0284 b hb (by omega) (by omega)
        else
          if h_51922850 : b < 51922850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0285 b hb (by omega) (by omega)
          else
            if h_51922860 : b < 51922860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0286 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0287 b hb (by omega) (by omega)
    else
      if h_51922930 : b < 51922930 then
        if h_51922900 : b < 51922900 then
          if h_51922880 : b < 51922880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0288 b hb (by omega) (by omega)
          else
            if h_51922890 : b < 51922890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0289 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0290 b hb (by omega) (by omega)
        else
          if h_51922910 : b < 51922910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0291 b hb (by omega) (by omega)
          else
            if h_51922920 : b < 51922920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0292 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0293 b hb (by omega) (by omega)
      else
        if h_51922960 : b < 51922960 then
          if h_51922940 : b < 51922940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0294 b hb (by omega) (by omega)
          else
            if h_51922950 : b < 51922950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0295 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0296 b hb (by omega) (by omega)
        else
          if h_51922980 : b < 51922980 then
            if h_51922970 : b < 51922970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0297 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0298 b hb (by omega) (by omega)
          else
            if h_51922990 : b < 51922990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0299 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0300 b hb (by omega) (by omega)
