-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp088
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:12:55.466319+00:00
-- url     : https://prove2.me/submissions/850fdf9d-be97-4ea9-84f9-bdef0324d064

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_ce.hex_21.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04351
import Theorems.hex_c3.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04352
import Theorems.hex_a4.hex_6c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04353
import Theorems.hex_ac.hex_ed.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04354
import Theorems.hex_9b.hex_db.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04355
import Theorems.hex_cf.hex_d1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04356
import Theorems.hex_3e.hex_30.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04357
import Theorems.hex_5f.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04358
import Theorems.hex_1b.hex_ac.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04359
import Theorems.hex_e7.hex_c4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04360
import Theorems.hex_6c.hex_28.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04361
import Theorems.hex_c6.hex_20.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04362
import Theorems.hex_c6.hex_bc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04363
import Theorems.hex_3d.hex_b5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04364
import Theorems.hex_0a.hex_3c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04365
import Theorems.hex_0d.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04366
import Theorems.hex_59.hex_b4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04367
import Theorems.hex_2b.hex_66.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04368
import Theorems.hex_6b.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04369
import Theorems.hex_b7.hex_6e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04370
import Theorems.hex_87.hex_a8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04371
import Theorems.hex_ad.hex_d1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04372
import Theorems.hex_7d.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04373
import Theorems.hex_16.hex_6c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04374
import Theorems.hex_c0.hex_4d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04375
import Theorems.hex_22.hex_b3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04376
import Theorems.hex_45.hex_f4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04377
import Theorems.hex_62.hex_a9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04378
import Theorems.hex_60.hex_cf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04379
import Theorems.hex_bf.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04380
import Theorems.hex_5f.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04381
import Theorems.hex_b0.hex_38.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04382
import Theorems.hex_6a.hex_79.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04383
import Theorems.hex_79.hex_36.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04384
import Theorems.hex_65.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04385
import Theorems.hex_65.hex_a4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04386
import Theorems.hex_55.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04387
import Theorems.hex_41.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04388
import Theorems.hex_9e.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04389
import Theorems.hex_97.hex_55.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04390
import Theorems.hex_e6.hex_d1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04391
import Theorems.hex_59.hex_b0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04392
import Theorems.hex_e3.hex_6e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04393
import Theorems.hex_db.hex_30.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04394
import Theorems.hex_42.hex_00.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04395
import Theorems.hex_f0.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04396
import Theorems.hex_ae.hex_1a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04397
import Theorems.hex_a1.hex_cd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04398
import Theorems.hex_30.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04399
import Theorems.hex_56.hex_dd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04400

theorem solution (n : Nat)
    (hn : 495672413417261 < n) (hupper : n <= 570899461905341) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_531953658135623 : n ≤ 531953658135623 then
    if h_512768019458039 : n ≤ 512768019458039 then
      if h_504146758701121 : n ≤ 504146758701121 then
        if h_499892580792551 : n ≤ 499892580792551 then
          if h_497075795897699 : n ≤ 497075795897699 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04351 n (by omega) (by omega)
          else
            if h_498481473318853 : n ≤ 498481473318853 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04352 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04353 n (by omega) (by omega)
        else
          if h_501306980378663 : n ≤ 501306980378663 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04354 n (by omega) (by omega)
          else
            if h_502723601202247 : n ≤ 502723601202247 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04355 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04356 n (by omega) (by omega)
      else
        if h_508439659978511 : n ≤ 508439659978511 then
          if h_505573725917959 : n ≤ 505573725917959 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04357 n (by omega) (by omega)
          else
            if h_507004826093569 : n ≤ 507004826093569 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04358 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04359 n (by omega) (by omega)
        else
          if h_509878016686037 : n ≤ 509878016686037 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04360 n (by omega) (by omega)
          else
            if h_511320437088953 : n ≤ 511320437088953 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04361 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04362 n (by omega) (by omega)
    else
      if h_521537046598901 : n ≤ 521537046598901 then
        if h_517134872683757 : n ≤ 517134872683757 then
          if h_514219690754051 : n ≤ 514219690754051 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04363 n (by omega) (by omega)
          else
            if h_515675001904787 : n ≤ 515675001904787 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04364 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04365 n (by omega) (by omega)
        else
          if h_518597944044743 : n ≤ 518597944044743 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04366 n (by omega) (by omega)
          else
            if h_520065226139231 : n ≤ 520065226139231 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04367 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04368 n (by omega) (by omega)
      else
        if h_525975126250339 : n ≤ 525975126250339 then
          if h_523013556459767 : n ≤ 523013556459767 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04369 n (by omega) (by omega)
          else
            if h_524491325464507 : n ≤ 524491325464507 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04370 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04371 n (by omega) (by omega)
        else
          if h_528956144651059 : n ≤ 528956144651059 then
            if h_527464008465787 : n ≤ 527464008465787 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04372 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04373 n (by omega) (by omega)
          else
            if h_530453475433657 : n ≤ 530453475433657 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04374 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04375 n (by omega) (by omega)
  else
    if h_550303031679131 : n ≤ 550303031679131 then
      if h_541050562157983 : n ≤ 541050562157983 then
        if h_536482068625421 : n ≤ 536482068625421 then
          if h_533459240936059 : n ≤ 533459240936059 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04376 n (by omega) (by omega)
          else
            if h_534969310238533 : n ≤ 534969310238533 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04377 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04378 n (by omega) (by omega)
        else
          if h_538000537383191 : n ≤ 538000537383191 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04379 n (by omega) (by omega)
          else
            if h_539523194500273 : n ≤ 539523194500273 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04380 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04381 n (by omega) (by omega)
      else
        if h_545656455753587 : n ≤ 545656455753587 then
          if h_542581298806597 : n ≤ 542581298806597 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04382 n (by omega) (by omega)
          else
            if h_544116345099181 : n ≤ 544116345099181 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04383 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04384 n (by omega) (by omega)
        else
          if h_547201316367227 : n ≤ 547201316367227 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04385 n (by omega) (by omega)
          else
            if h_548749578490307 : n ≤ 548749578490307 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04386 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04387 n (by omega) (by omega)
    else
      if h_559715704451741 : n ≤ 559715704451741 then
        if h_554989472879297 : n ≤ 554989472879297 then
          if h_551861027927879 : n ≤ 551861027927879 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04388 n (by omega) (by omega)
          else
            if h_553422874570669 : n ≤ 553422874570669 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04389 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04390 n (by omega) (by omega)
        else
          if h_556560266116147 : n ≤ 556560266116147 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04391 n (by omega) (by omega)
          else
            if h_558135831231397 : n ≤ 558135831231397 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04392 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04393 n (by omega) (by omega)
      else
        if h_564482407585933 : n ≤ 564482407585933 then
          if h_561300322398889 : n ≤ 561300322398889 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04394 n (by omega) (by omega)
          else
            if h_562888839941273 : n ≤ 562888839941273 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04395 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04396 n (by omega) (by omega)
        else
          if h_567680968745881 : n ≤ 567680968745881 then
            if h_566079701595977 : n ≤ 566079701595977 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04397 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04398 n (by omega) (by omega)
          else
            if h_569288075855077 : n ≤ 569288075855077 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04399 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04400 n (by omega) (by omega)
