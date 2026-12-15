-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp048
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:08.753842+00:00
-- url     : https://prove2.me/submissions/03fd6d18-6a01-4611-bf7b-f070e3b51aae

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_82.hex_85.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02351
import Theorems.hex_d3.hex_0f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02352
import Theorems.hex_6b.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02353
import Theorems.hex_8b.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02354
import Theorems.hex_60.hex_3d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02355
import Theorems.hex_8b.hex_f9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02356
import Theorems.hex_8f.hex_45.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02357
import Theorems.hex_53.hex_49.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02358
import Theorems.hex_d6.hex_05.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02359
import Theorems.hex_fc.hex_cb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02360
import Theorems.hex_02.hex_b0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02361
import Theorems.hex_f3.hex_50.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02362
import Theorems.hex_6d.hex_98.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02363
import Theorems.hex_b2.hex_60.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02364
import Theorems.hex_70.hex_db.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02365
import Theorems.hex_fa.hex_1f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02366
import Theorems.hex_77.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02367
import Theorems.hex_76.hex_39.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02368
import Theorems.hex_c3.hex_73.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02369
import Theorems.hex_e3.hex_e2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02370
import Theorems.hex_a2.hex_51.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02371
import Theorems.hex_32.hex_6f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02372
import Theorems.hex_32.hex_cc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02373
import Theorems.hex_f7.hex_f3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02374
import Theorems.hex_38.hex_76.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02375
import Theorems.hex_a9.hex_63.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02376
import Theorems.hex_d6.hex_a4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02377
import Theorems.hex_3f.hex_8f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02378
import Theorems.hex_b9.hex_e9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02379
import Theorems.hex_57.hex_c3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02380
import Theorems.hex_92.hex_f4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02381
import Theorems.hex_7e.hex_21.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02382
import Theorems.hex_91.hex_24.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02383
import Theorems.hex_4f.hex_dd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02384
import Theorems.hex_a0.hex_bb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02385
import Theorems.hex_d2.hex_80.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02386
import Theorems.hex_7f.hex_ef.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02387
import Theorems.hex_c1.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02388
import Theorems.hex_c3.hex_0d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02389
import Theorems.hex_85.hex_74.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02390
import Theorems.hex_ea.hex_d5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02391
import Theorems.hex_a1.hex_f0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02392
import Theorems.hex_69.hex_95.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02393
import Theorems.hex_24.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02394
import Theorems.hex_da.hex_37.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02395
import Theorems.hex_d9.hex_13.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02396
import Theorems.hex_e6.hex_71.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02397
import Theorems.hex_70.hex_4c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02398
import Theorems.hex_44.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02399
import Theorems.hex_f5.hex_36.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02400

theorem solution (n : Nat)
    (hn : 3042386133557 < n) (hupper : n <= 3443870585447) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_3237508437749 : n ≤ 3237508437749 then
    if h_3135063090373 : n ≤ 3135063090373 then
      if h_3088538786401 : n ≤ 3088538786401 then
        if h_3065415886943 : n ≤ 3065415886943 then
          if h_3050052354211 : n ≤ 3050052354211 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02351 n (by omega) (by omega)
          else
            if h_3057728941523 : n ≤ 3057728941523 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02352 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02353 n (by omega) (by omega)
        else
          if h_3073113181981 : n ≤ 3073113181981 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02354 n (by omega) (by omega)
          else
            if h_3080820817973 : n ≤ 3080820817973 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02355 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02356 n (by omega) (by omega)
      else
        if h_3111754599571 : n ≤ 3111754599571 then
          if h_3096267078661 : n ≤ 3096267078661 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02357 n (by omega) (by omega)
          else
            if h_3104005685951 : n ≤ 3104005685951 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02358 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02359 n (by omega) (by omega)
        else
          if h_3119513810759 : n ≤ 3119513810759 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02360 n (by omega) (by omega)
          else
            if h_3127283310653 : n ≤ 3127283310653 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02361 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02362 n (by omega) (by omega)
    else
      if h_3181975658333 : n ≤ 3181975658333 then
        if h_3158464018847 : n ≤ 3158464018847 then
          if h_3142853140957 : n ≤ 3142853140957 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02363 n (by omega) (by omega)
          else
            if h_3150653453413 : n ≤ 3150653453413 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02364 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02365 n (by omega) (by omega)
        else
          if h_3166284827939 : n ≤ 3166284827939 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02366 n (by omega) (by omega)
          else
            if h_3174120547469 : n ≤ 3174120547469 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02367 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02368 n (by omega) (by omega)
      else
        if h_3205657819451 : n ≤ 3205657819451 then
          if h_3189850208507 : n ≤ 3189850208507 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02369 n (by omega) (by omega)
          else
            if h_3197744246131 : n ≤ 3197744246131 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02370 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02371 n (by omega) (by omega)
        else
          if h_3221543766373 : n ≤ 3221543766373 then
            if h_3213590976773 : n ≤ 3213590976773 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02372 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02373 n (by omega) (by omega)
          else
            if h_3229516237187 : n ≤ 3229516237187 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02374 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02375 n (by omega) (by omega)
  else
    if h_3334971660353 : n ≤ 3334971660353 then
      if h_3285878708921 : n ≤ 3285878708921 then
        if h_3261603906917 : n ≤ 3261603906917 then
          if h_3245520416923 : n ≤ 3245520416923 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02376 n (by omega) (by omega)
          else
            if h_3253552223587 : n ≤ 3253552223587 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02377 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02378 n (by omega) (by omega)
        else
          if h_3269675515993 : n ≤ 3269675515993 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02379 n (by omega) (by omega)
          else
            if h_3277767100193 : n ≤ 3277767100193 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02380 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02381 n (by omega) (by omega)
      else
        if h_3310334178587 : n ≤ 3310334178587 then
          if h_3294010391759 : n ≤ 3294010391759 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02382 n (by omega) (by omega)
          else
            if h_3302162198389 : n ≤ 3302162198389 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02383 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02384 n (by omega) (by omega)
        else
          if h_3318526382239 : n ≤ 3318526382239 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02385 n (by omega) (by omega)
          else
            if h_3326738859427 : n ≤ 3326738859427 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02386 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02387 n (by omega) (by omega)
    else
      if h_3384798089063 : n ≤ 3384798089063 then
        if h_3359792508997 : n ≤ 3359792508997 then
          if h_3343224835253 : n ≤ 3343224835253 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02388 n (by omega) (by omega)
          else
            if h_3351498434633 : n ≤ 3351498434633 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02389 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02390 n (by omega) (by omega)
        else
          if h_3368107108939 : n ≤ 3368107108939 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02391 n (by omega) (by omega)
          else
            if h_3376442285323 : n ≤ 3376442285323 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02392 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02393 n (by omega) (by omega)
      else
        if h_3409989775681 : n ≤ 3409989775681 then
          if h_3393174571253 : n ≤ 3393174571253 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02394 n (by omega) (by omega)
          else
            if h_3401571783037 : n ≤ 3401571783037 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02395 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02396 n (by omega) (by omega)
        else
          if h_3426888309353 : n ≤ 3426888309353 then
            if h_3418428600547 : n ≤ 3418428600547 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02397 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02398 n (by omega) (by omega)
          else
            if h_3435368953759 : n ≤ 3435368953759 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02399 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02400 n (by omega) (by omega)
