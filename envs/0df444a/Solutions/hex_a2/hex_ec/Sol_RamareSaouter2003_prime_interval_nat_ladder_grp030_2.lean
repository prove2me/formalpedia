-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp030
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:25.332277+00:00
-- url     : https://prove2.me/submissions/325d00bf-3ee8-4dd3-a6eb-f4b3ede20025

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_cc.hex_97.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01451
import Theorems.hex_97.hex_e1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01452
import Theorems.hex_a4.hex_7c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01453
import Theorems.hex_26.hex_34.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01454
import Theorems.hex_77.hex_f8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01455
import Theorems.hex_05.hex_f8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01456
import Theorems.hex_3d.hex_76.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01457
import Theorems.hex_64.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01458
import Theorems.hex_07.hex_59.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01459
import Theorems.hex_59.hex_d7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01460
import Theorems.hex_70.hex_12.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01461
import Theorems.hex_7c.hex_9e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01462
import Theorems.hex_08.hex_1c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01463
import Theorems.hex_bc.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01464
import Theorems.hex_d4.hex_9d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01465
import Theorems.hex_40.hex_59.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01466
import Theorems.hex_80.hex_8f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01467
import Theorems.hex_98.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01468
import Theorems.hex_08.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01469
import Theorems.hex_08.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01470
import Theorems.hex_74.hex_b9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01471
import Theorems.hex_71.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01472
import Theorems.hex_26.hex_4f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01473
import Theorems.hex_08.hex_b6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01474
import Theorems.hex_06.hex_0d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01475
import Theorems.hex_cd.hex_ed.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01476
import Theorems.hex_61.hex_2c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01477
import Theorems.hex_d4.hex_93.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01478
import Theorems.hex_dc.hex_c4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01479
import Theorems.hex_bc.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01480
import Theorems.hex_f0.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01481
import Theorems.hex_c6.hex_b5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01482
import Theorems.hex_ee.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01483
import Theorems.hex_8e.hex_8b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01484
import Theorems.hex_33.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01485
import Theorems.hex_e9.hex_8f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01486
import Theorems.hex_b1.hex_15.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01487
import Theorems.hex_34.hex_d8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01488
import Theorems.hex_d0.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01489
import Theorems.hex_2a.hex_97.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01490
import Theorems.hex_57.hex_da.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01491
import Theorems.hex_c8.hex_50.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01492
import Theorems.hex_5a.hex_07.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01493
import Theorems.hex_a7.hex_f8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01494
import Theorems.hex_44.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01495
import Theorems.hex_77.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01496
import Theorems.hex_08.hex_51.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01497
import Theorems.hex_ba.hex_a2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01498
import Theorems.hex_12.hex_e3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01499
import Theorems.hex_50.hex_3a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01500

theorem solution (n : Nat)
    (hn : 312172099721 < n) (hupper : n <= 354000949151) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_332423192623 : n ≤ 332423192623 then
    if h_321732382507 : n ≤ 321732382507 then
      if h_316915859339 : n ≤ 316915859339 then
        if h_314534953801 : n ≤ 314534953801 then
          if h_312957720589 : n ≤ 312957720589 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01451 n (by omega) (by omega)
          else
            if h_313745336899 : n ≤ 313745336899 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01452 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01453 n (by omega) (by omega)
        else
          if h_315326576443 : n ≤ 315326576443 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01454 n (by omega) (by omega)
          else
            if h_316120209857 : n ≤ 316120209857 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01455 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01456 n (by omega) (by omega)
      else
        if h_319314955517 : n ≤ 319314955517 then
          if h_317713529983 : n ≤ 317713529983 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01457 n (by omega) (by omega)
          else
            if h_318513226991 : n ≤ 318513226991 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01458 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01459 n (by omega) (by omega)
        else
          if h_320118720787 : n ≤ 320118720787 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01460 n (by omega) (by omega)
          else
            if h_320924528047 : n ≤ 320924528047 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01461 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01462 n (by omega) (by omega)
    else
      if h_326622795391 : n ≤ 326622795391 then
        if h_324168281653 : n ≤ 324168281653 then
          if h_322542289429 : n ≤ 322542289429 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01463 n (by omega) (by omega)
          else
            if h_323354254049 : n ≤ 323354254049 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01464 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01465 n (by omega) (by omega)
        else
          if h_324984377569 : n ≤ 324984377569 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01466 n (by omega) (by omega)
          else
            if h_325802547001 : n ≤ 325802547001 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01467 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01468 n (by omega) (by omega)
      else
        if h_329096067319 : n ≤ 329096067319 then
          if h_327445128007 : n ≤ 327445128007 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01469 n (by omega) (by omega)
          else
            if h_328269550207 : n ≤ 328269550207 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01470 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01471 n (by omega) (by omega)
        else
          if h_330755407819 : n ≤ 330755407819 then
            if h_329924684699 : n ≤ 329924684699 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01472 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01473 n (by omega) (by omega)
          else
            if h_331588241923 : n ≤ 331588241923 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01474 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01475 n (by omega) (by omega)
  else
    if h_342609677981 : n ≤ 342609677981 then
      if h_337477648159 : n ≤ 337477648159 then
        if h_334940798051 : n ≤ 334940798051 then
          if h_333260265281 : n ≤ 333260265281 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01476 n (by omega) (by omega)
          else
            if h_334099465303 : n ≤ 334099465303 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01477 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01478 n (by omega) (by omega)
        else
          if h_335784269201 : n ≤ 335784269201 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01479 n (by omega) (by omega)
          else
            if h_336629884039 : n ≤ 336629884039 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01480 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01481 n (by omega) (by omega)
      else
        if h_340033891709 : n ≤ 340033891709 then
          if h_338327567177 : n ≤ 338327567177 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01482 n (by omega) (by omega)
          else
            if h_339179646511 : n ≤ 339179646511 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01483 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01484 n (by omega) (by omega)
        else
          if h_340890308261 : n ≤ 340890308261 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01485 n (by omega) (by omega)
          else
            if h_341748901873 : n ≤ 341748901873 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01486 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01487 n (by omega) (by omega)
    else
      if h_347820483317 : n ≤ 347820483317 then
        if h_345205157911 : n ≤ 345205157911 then
          if h_343472642333 : n ≤ 343472642333 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01488 n (by omega) (by omega)
          else
            if h_344337800383 : n ≤ 344337800383 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01489 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01490 n (by omega) (by omega)
        else
          if h_346074720469 : n ≤ 346074720469 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01491 n (by omega) (by omega)
          else
            if h_346946493659 : n ≤ 346946493659 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01492 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01493 n (by omega) (by omega)
      else
        if h_350455807579 : n ≤ 350455807579 then
          if h_348696695059 : n ≤ 348696695059 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01494 n (by omega) (by omega)
          else
            if h_349575134569 : n ≤ 349575134569 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01495 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01496 n (by omega) (by omega)
        else
          if h_352223876929 : n ≤ 352223876929 then
            if h_351338719813 : n ≤ 351338719813 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01497 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01498 n (by omega) (by omega)
          else
            if h_353111284819 : n ≤ 353111284819 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01499 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01500 n (by omega) (by omega)
