-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp150
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:19.422618+00:00
-- url     : https://prove2.me/submissions/af73fa03-215b-432d-8047-05771e075c00

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_42.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07444
import Theorems.hex_6a.hex_5c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07445
import Theorems.hex_d9.hex_51.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07446
import Theorems.hex_6c.hex_9e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07447
import Theorems.hex_ca.hex_19.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07448
import Theorems.hex_49.hex_13.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07449
import Theorems.hex_0b.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07450
import Theorems.hex_d6.hex_11.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07451
import Theorems.hex_1d.hex_ec.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07452
import Theorems.hex_0a.hex_aa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07453
import Theorems.hex_8d.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07454
import Theorems.hex_ac.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07455
import Theorems.hex_19.hex_09.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07456
import Theorems.hex_9b.hex_a4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07457
import Theorems.hex_52.hex_8b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07458
import Theorems.hex_00.hex_d2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07459
import Theorems.hex_a2.hex_cb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07460
import Theorems.hex_f4.hex_73.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07461
import Theorems.hex_26.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07462
import Theorems.hex_87.hex_0d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07463
import Theorems.hex_1d.hex_15.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07464
import Theorems.hex_16.hex_b6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07465
import Theorems.hex_33.hex_15.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07466
import Theorems.hex_df.hex_20.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07467
import Theorems.hex_87.hex_0e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07468
import Theorems.hex_c3.hex_2f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07469
import Theorems.hex_2b.hex_65.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07470
import Theorems.hex_32.hex_4f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07471
import Theorems.hex_1a.hex_61.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07472
import Theorems.hex_55.hex_8e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07473
import Theorems.hex_ad.hex_20.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07474
import Theorems.hex_96.hex_8d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07475
import Theorems.hex_80.hex_d8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07476
import Theorems.hex_cd.hex_e2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07477
import Theorems.hex_c9.hex_fe.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07478
import Theorems.hex_43.hex_b9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07479
import Theorems.hex_15.hex_55.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07480
import Theorems.hex_df.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07481
import Theorems.hex_62.hex_f2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07482
import Theorems.hex_40.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07483
import Theorems.hex_05.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07484
import Theorems.hex_d5.hex_30.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07485
import Theorems.hex_1b.hex_80.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07486
import Theorems.hex_b7.hex_92.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07487
import Theorems.hex_d7.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07488
import Theorems.hex_97.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07489
import Theorems.hex_1a.hex_e7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07490
import Theorems.hex_61.hex_51.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07491
import Theorems.hex_a1.hex_19.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07492

theorem solution (n : Nat)
    (hn : 3108818837989423529 < n) (hupper : n <= 3570765072310602017) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_3327088744744848143 : n ≤ 3327088744744848143 then
    if h_3216102348442054481 : n ≤ 3216102348442054481 then
      if h_3162005533667081267 : n ≤ 3162005533667081267 then
        if h_3135299426455452439 : n ≤ 3135299426455452439 then
          if h_3117620812467359521 : n ≤ 3117620812467359521 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07444 n (by omega) (by omega)
          else
            if h_3126447674233817449 : n ≤ 3126447674233817449 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07445 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07446 n (by omega) (by omega)
        else
          if h_3144176355794867413 : n ≤ 3144176355794867413 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07447 n (by omega) (by omega)
          else
            if h_3153078380731191659 : n ≤ 3153078380731191659 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07448 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07449 n (by omega) (by omega)
      else
        if h_3188939293567667527 : n ≤ 3188939293567667527 then
          if h_3170958102111509419 : n ≤ 3170958102111509419 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07450 n (by omega) (by omega)
          else
            if h_3179935927166963707 : n ≤ 3179935927166963707 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07451 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07452 n (by omega) (by omega)
        else
          if h_3197968052326873481 : n ≤ 3197968052326873481 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07453 n (by omega) (by omega)
          else
            if h_3207022328477248069 : n ≤ 3207022328477248069 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07454 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07455 n (by omega) (by omega)
    else
      if h_3271124877575100319 : n ≤ 3271124877575100319 then
        if h_3243497045650888891 : n ≤ 3243497045650888891 then
          if h_3225208116952232407 : n ≤ 3225208116952232407 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07456 n (by omega) (by omega)
          else
            if h_3234339659575040711 : n ≤ 3234339659575040711 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07457 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07458 n (by omega) (by omega)
        else
          if h_3252680383926929441 : n ≤ 3252680383926929441 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07459 n (by omega) (by omega)
          else
            if h_3261889649874580997 : n ≤ 3261889649874580997 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07460 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07461 n (by omega) (by omega)
      else
        if h_3298988052324513943 : n ≤ 3298988052324513943 then
          if h_3280386261763660051 : n ≤ 3280386261763660051 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07462 n (by omega) (by omega)
          else
            if h_3289674022883855119 : n ≤ 3289674022883855119 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07463 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07464 n (by omega) (by omega)
        else
          if h_3308328460687660141 : n ≤ 3308328460687660141 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07465 n (by omega) (by omega)
          else
            if h_3317695348070404487 : n ≤ 3317695348070404487 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07466 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07467 n (by omega) (by omega)
  else
    if h_3441905279094360241 : n ≤ 3441905279094360241 then
      if h_3384010020838215361 : n ≤ 3384010020838215361 then
        if h_3355428569617496347 : n ≤ 3355428569617496347 then
          if h_3336508630774849471 : n ≤ 3336508630774849471 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07468 n (by omega) (by omega)
          else
            if h_3345955295656499297 : n ≤ 3345955295656499297 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07469 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07470 n (by omega) (by omega)
        else
          if h_3364928773211284507 : n ≤ 3364928773211284507 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07471 n (by omega) (by omega)
          else
            if h_3374455919260895789 : n ≤ 3374455919260895789 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07472 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07473 n (by omega) (by omega)
      else
        if h_3412834954565117989 : n ≤ 3412834954565117989 then
          if h_3393591187338829937 : n ≤ 3393591187338829937 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07474 n (by omega) (by omega)
          else
            if h_3403199460927645037 : n ≤ 3403199460927645037 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07475 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07476 n (by omega) (by omega)
        else
          if h_3422497641069628237 : n ≤ 3422497641069628237 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07477 n (by omega) (by omega)
          else
            if h_3432187737228080903 : n ≤ 3432187737228080903 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07478 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07479 n (by omega) (by omega)
    else
      if h_3500790984097496429 : n ≤ 3500790984097496429 then
        if h_3471223258307372699 : n ≤ 3471223258307372699 then
          if h_3451650324672763237 : n ≤ 3451650324672763237 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07480 n (by omega) (by omega)
          else
            if h_3461422906665533807 : n ≤ 3461422906665533807 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07481 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07482 n (by omega) (by omega)
        else
          if h_3481051337947980289 : n ≤ 3481051337947980289 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07483 n (by omega) (by omega)
          else
            if h_3490907238020291261 : n ≤ 3490907238020291261 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07484 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07485 n (by omega) (by omega)
      else
        if h_3530610270033598417 : n ≤ 3530610270033598417 then
          if h_3510702747305632261 : n ≤ 3510702747305632261 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07486 n (by omega) (by omega)
          else
            if h_3520642271649578213 : n ≤ 3520642271649578213 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07487 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07488 n (by omega) (by omega)
        else
          if h_3550630941490968029 : n ≤ 3550630941490968029 then
            if h_3540606430876078387 : n ≤ 3540606430876078387 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07489 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07490 n (by omega) (by omega)
          else
            if h_3560683684713777679 : n ≤ 3560683684713777679 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07491 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07492 n (by omega) (by omega)
