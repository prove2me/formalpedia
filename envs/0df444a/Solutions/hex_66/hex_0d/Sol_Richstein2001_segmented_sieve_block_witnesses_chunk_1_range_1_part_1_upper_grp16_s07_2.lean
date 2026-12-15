-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_s07
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:35:34.741142+00:00
-- url     : https://prove2.me/submissions/c63bfcda-6186-4985-989c-d3203463f569

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_70.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0301
import Theorems.hex_b5.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0302
import Theorems.hex_a7.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0303
import Theorems.hex_32.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0304
import Theorems.hex_54.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0305
import Theorems.hex_08.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0306
import Theorems.hex_5a.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0307
import Theorems.hex_64.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0308
import Theorems.hex_30.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0309
import Theorems.hex_6f.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0310
import Theorems.hex_6a.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0311
import Theorems.hex_b3.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0312
import Theorems.hex_3b.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0313
import Theorems.hex_47.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0314
import Theorems.hex_e2.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0315
import Theorems.hex_14.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0316
import Theorems.hex_ef.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0317
import Theorems.hex_28.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0318
import Theorems.hex_0d.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0319
import Theorems.hex_20.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0320
import Theorems.hex_b7.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0321
import Theorems.hex_fb.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0322
import Theorems.hex_c8.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0323
import Theorems.hex_e3.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0324
import Theorems.hex_74.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0325
import Theorems.hex_2a.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0326
import Theorems.hex_dd.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0327
import Theorems.hex_29.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0328
import Theorems.hex_a7.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0329
import Theorems.hex_51.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0330
import Theorems.hex_62.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0331
import Theorems.hex_15.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0332
import Theorems.hex_39.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0333
import Theorems.hex_04.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0334
import Theorems.hex_23.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0335
import Theorems.hex_9b.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0336
import Theorems.hex_01.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0337
import Theorems.hex_ee.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0338
import Theorems.hex_60.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0339
import Theorems.hex_6a.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0340
import Theorems.hex_8b.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0341
import Theorems.hex_34.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0342
import Theorems.hex_be.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0343
import Theorems.hex_97.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0344
import Theorems.hex_df.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0345
import Theorems.hex_75.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0346
import Theorems.hex_7c.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0347
import Theorems.hex_db.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0348
import Theorems.hex_d7.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0349
import Theorems.hex_47.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0350

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50755500 <= b) (hhi : b < 50756000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50755750 : b < 50755750 then
    if h_50755620 : b < 50755620 then
      if h_50755560 : b < 50755560 then
        if h_50755530 : b < 50755530 then
          if h_50755510 : b < 50755510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0301 b hb (by omega) (by omega)
          else
            if h_50755520 : b < 50755520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0302 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0303 b hb (by omega) (by omega)
        else
          if h_50755540 : b < 50755540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0304 b hb (by omega) (by omega)
          else
            if h_50755550 : b < 50755550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0305 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0306 b hb (by omega) (by omega)
      else
        if h_50755590 : b < 50755590 then
          if h_50755570 : b < 50755570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0307 b hb (by omega) (by omega)
          else
            if h_50755580 : b < 50755580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0308 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0309 b hb (by omega) (by omega)
        else
          if h_50755600 : b < 50755600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0310 b hb (by omega) (by omega)
          else
            if h_50755610 : b < 50755610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0311 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0312 b hb (by omega) (by omega)
    else
      if h_50755680 : b < 50755680 then
        if h_50755650 : b < 50755650 then
          if h_50755630 : b < 50755630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0313 b hb (by omega) (by omega)
          else
            if h_50755640 : b < 50755640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0314 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0315 b hb (by omega) (by omega)
        else
          if h_50755660 : b < 50755660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0316 b hb (by omega) (by omega)
          else
            if h_50755670 : b < 50755670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0317 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0318 b hb (by omega) (by omega)
      else
        if h_50755710 : b < 50755710 then
          if h_50755690 : b < 50755690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0319 b hb (by omega) (by omega)
          else
            if h_50755700 : b < 50755700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0320 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0321 b hb (by omega) (by omega)
        else
          if h_50755730 : b < 50755730 then
            if h_50755720 : b < 50755720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0322 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0323 b hb (by omega) (by omega)
          else
            if h_50755740 : b < 50755740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0324 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0325 b hb (by omega) (by omega)
  else
    if h_50755870 : b < 50755870 then
      if h_50755810 : b < 50755810 then
        if h_50755780 : b < 50755780 then
          if h_50755760 : b < 50755760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0326 b hb (by omega) (by omega)
          else
            if h_50755770 : b < 50755770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0327 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0328 b hb (by omega) (by omega)
        else
          if h_50755790 : b < 50755790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0329 b hb (by omega) (by omega)
          else
            if h_50755800 : b < 50755800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0330 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0331 b hb (by omega) (by omega)
      else
        if h_50755840 : b < 50755840 then
          if h_50755820 : b < 50755820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0332 b hb (by omega) (by omega)
          else
            if h_50755830 : b < 50755830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0333 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0334 b hb (by omega) (by omega)
        else
          if h_50755850 : b < 50755850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0335 b hb (by omega) (by omega)
          else
            if h_50755860 : b < 50755860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0336 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0337 b hb (by omega) (by omega)
    else
      if h_50755930 : b < 50755930 then
        if h_50755900 : b < 50755900 then
          if h_50755880 : b < 50755880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0338 b hb (by omega) (by omega)
          else
            if h_50755890 : b < 50755890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0339 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0340 b hb (by omega) (by omega)
        else
          if h_50755910 : b < 50755910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0341 b hb (by omega) (by omega)
          else
            if h_50755920 : b < 50755920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0342 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0343 b hb (by omega) (by omega)
      else
        if h_50755960 : b < 50755960 then
          if h_50755940 : b < 50755940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0344 b hb (by omega) (by omega)
          else
            if h_50755950 : b < 50755950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0345 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0346 b hb (by omega) (by omega)
        else
          if h_50755980 : b < 50755980 then
            if h_50755970 : b < 50755970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0347 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0348 b hb (by omega) (by omega)
          else
            if h_50755990 : b < 50755990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0349 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k0350 b hb (by omega) (by omega)
