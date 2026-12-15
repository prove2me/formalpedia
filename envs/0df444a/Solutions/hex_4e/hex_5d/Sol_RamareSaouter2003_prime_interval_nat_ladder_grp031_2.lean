-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp031
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:25.287481+00:00
-- url     : https://prove2.me/submissions/196b0fad-8cfb-4237-8305-b5d719dc1039

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_d8.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01501
import Theorems.hex_93.hex_1d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01502
import Theorems.hex_75.hex_85.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01503
import Theorems.hex_dd.hex_4a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01504
import Theorems.hex_80.hex_5e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01505
import Theorems.hex_9b.hex_b7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01506
import Theorems.hex_32.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01507
import Theorems.hex_d2.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01508
import Theorems.hex_60.hex_68.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01509
import Theorems.hex_0e.hex_b6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01510
import Theorems.hex_9a.hex_48.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01511
import Theorems.hex_18.hex_8c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01512
import Theorems.hex_5b.hex_e2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01513
import Theorems.hex_1b.hex_47.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01514
import Theorems.hex_6d.hex_bc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01515
import Theorems.hex_8c.hex_39.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01516
import Theorems.hex_3c.hex_a5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01517
import Theorems.hex_6c.hex_e1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01518
import Theorems.hex_b3.hex_cb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01519
import Theorems.hex_0a.hex_dc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01520
import Theorems.hex_86.hex_c3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01521
import Theorems.hex_ed.hex_63.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01522
import Theorems.hex_9e.hex_48.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01523
import Theorems.hex_45.hex_07.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01524
import Theorems.hex_e0.hex_55.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01525
import Theorems.hex_b3.hex_0a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01526
import Theorems.hex_25.hex_07.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01527
import Theorems.hex_fd.hex_06.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01528
import Theorems.hex_ce.hex_ac.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01529
import Theorems.hex_8d.hex_b3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01530
import Theorems.hex_3a.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01531
import Theorems.hex_2a.hex_68.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01532
import Theorems.hex_10.hex_0d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01533
import Theorems.hex_56.hex_90.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01534
import Theorems.hex_ef.hex_30.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01535
import Theorems.hex_8d.hex_c5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01536
import Theorems.hex_c7.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01537
import Theorems.hex_4c.hex_e5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01538
import Theorems.hex_8e.hex_c7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01539
import Theorems.hex_37.hex_8c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01540
import Theorems.hex_de.hex_73.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01541
import Theorems.hex_d5.hex_9e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01542
import Theorems.hex_71.hex_27.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01543
import Theorems.hex_41.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01544
import Theorems.hex_6c.hex_28.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01545
import Theorems.hex_49.hex_b5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01546
import Theorems.hex_92.hex_79.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01547
import Theorems.hex_0c.hex_e2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01548
import Theorems.hex_e4.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01549
import Theorems.hex_e9.hex_e8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01550

theorem solution (n : Nat)
    (hn : 354000949151 < n) (hupper : n <= 401493320309) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_376993121363 : n ≤ 376993121363 then
    if h_364855050613 : n ≤ 364855050613 then
      if h_359386647083 : n ≤ 359386647083 then
        if h_356683539269 : n ≤ 356683539269 then
          if h_354892875833 : n ≤ 354892875833 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01501 n (by omega) (by omega)
          else
            if h_355787070599 : n ≤ 355787070599 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01502 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01503 n (by omega) (by omega)
        else
          if h_357582287681 : n ≤ 357582287681 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01504 n (by omega) (by omega)
          else
            if h_358483321591 : n ≤ 358483321591 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01505 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01506 n (by omega) (by omega)
      else
        if h_362110430863 : n ≤ 362110430863 then
          if h_360292269811 : n ≤ 360292269811 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01507 n (by omega) (by omega)
          else
            if h_361200195679 : n ≤ 361200195679 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01508 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01509 n (by omega) (by omega)
        else
          if h_363022981147 : n ≤ 363022981147 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01510 n (by omega) (by omega)
          else
            if h_363937852379 : n ≤ 363937852379 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01511 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01512 n (by omega) (by omega)
    else
      if h_370407442169 : n ≤ 370407442169 then
        if h_367620667067 : n ≤ 367620667067 then
          if h_365774581849 : n ≤ 365774581849 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01513 n (by omega) (by omega)
          else
            if h_366696451973 : n ≤ 366696451973 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01514 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01515 n (by omega) (by omega)
        else
          if h_368547233081 : n ≤ 368547233081 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01516 n (by omega) (by omega)
          else
            if h_369476156087 : n ≤ 369476156087 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01517 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01518 n (by omega) (by omega)
      else
        if h_373215539383 : n ≤ 373215539383 then
          if h_371341097321 : n ≤ 371341097321 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01519 n (by omega) (by omega)
          else
            if h_372277127711 : n ≤ 372277127711 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01520 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01521 n (by omega) (by omega)
        else
          if h_375099531041 : n ≤ 375099531041 then
            if h_374156338429 : n ≤ 374156338429 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01522 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01523 n (by omega) (by omega)
          else
            if h_376045123301 : n ≤ 376045123301 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01524 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01525 n (by omega) (by omega)
  else
    if h_388559017657 : n ≤ 388559017657 then
      if h_382731979271 : n ≤ 382731979271 then
        if h_379851612319 : n ≤ 379851612319 then
          if h_377943531403 : n ≤ 377943531403 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01526 n (by omega) (by omega)
          else
            if h_378896359579 : n ≤ 378896359579 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01527 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01528 n (by omega) (by omega)
        else
          if h_380809295611 : n ≤ 380809295611 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01529 n (by omega) (by omega)
          else
            if h_381769415873 : n ≤ 381769415873 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01530 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01531 n (by omega) (by omega)
      else
        if h_385634390887 : n ≤ 385634390887 then
          if h_383696992031 : n ≤ 383696992031 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01532 n (by omega) (by omega)
          else
            if h_384664460459 : n ≤ 384664460459 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01533 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01534 n (by omega) (by omega)
        else
          if h_386606789689 : n ≤ 386606789689 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01535 n (by omega) (by omega)
          else
            if h_387581663159 : n ≤ 387581663159 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01536 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01537 n (by omega) (by omega)
    else
      if h_394475603887 : n ≤ 394475603887 then
        if h_391506030977 : n ≤ 391506030977 then
          if h_389538859561 : n ≤ 389538859561 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01538 n (by omega) (by omega)
          else
            if h_390521195209 : n ≤ 390521195209 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01539 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01540 n (by omega) (by omega)
        else
          if h_392493373423 : n ≤ 392493373423 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01541 n (by omega) (by omega)
          else
            if h_393483228893 : n ≤ 393483228893 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01542 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01543 n (by omega) (by omega)
      else
        if h_397467910501 : n ≤ 397467910501 then
          if h_395470504861 : n ≤ 395470504861 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01544 n (by omega) (by omega)
          else
            if h_396467938147 : n ≤ 396467938147 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01545 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01546 n (by omega) (by omega)
        else
          if h_399475498273 : n ≤ 399475498273 then
            if h_398470428361 : n ≤ 398470428361 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01547 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01548 n (by omega) (by omega)
          else
            if h_400483126669 : n ≤ 400483126669 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01549 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01550 n (by omega) (by omega)
