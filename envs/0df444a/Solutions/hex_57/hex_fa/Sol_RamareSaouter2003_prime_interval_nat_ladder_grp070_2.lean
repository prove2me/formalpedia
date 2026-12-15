-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp070
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:13:33.516546+00:00
-- url     : https://prove2.me/submissions/2654ca5e-8319-422a-b66c-c4cbfdca1835

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_b1.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03451
import Theorems.hex_30.hex_ca.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03452
import Theorems.hex_65.hex_cf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03453
import Theorems.hex_0d.hex_85.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03454
import Theorems.hex_0f.hex_4b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03455
import Theorems.hex_1d.hex_8e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03456
import Theorems.hex_e7.hex_c9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03457
import Theorems.hex_62.hex_f3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03458
import Theorems.hex_a1.hex_ea.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03459
import Theorems.hex_86.hex_3d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03460
import Theorems.hex_2b.hex_56.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03461
import Theorems.hex_e5.hex_f5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03462
import Theorems.hex_30.hex_8c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03463
import Theorems.hex_26.hex_72.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03464
import Theorems.hex_aa.hex_54.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03465
import Theorems.hex_09.hex_90.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03466
import Theorems.hex_a8.hex_24.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03467
import Theorems.hex_5d.hex_ad.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03468
import Theorems.hex_b2.hex_c7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03469
import Theorems.hex_d4.hex_db.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03470
import Theorems.hex_7c.hex_48.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03471
import Theorems.hex_c6.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03472
import Theorems.hex_e4.hex_47.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03473
import Theorems.hex_ab.hex_9a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03474
import Theorems.hex_38.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03475
import Theorems.hex_39.hex_f0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03476
import Theorems.hex_4a.hex_81.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03477
import Theorems.hex_93.hex_f0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03478
import Theorems.hex_f2.hex_ea.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03479
import Theorems.hex_28.hex_be.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03480
import Theorems.hex_ba.hex_6f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03481
import Theorems.hex_4a.hex_b5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03482
import Theorems.hex_7f.hex_50.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03483
import Theorems.hex_2a.hex_60.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03484
import Theorems.hex_2a.hex_a1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03485
import Theorems.hex_25.hex_a8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03486
import Theorems.hex_81.hex_50.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03487
import Theorems.hex_bd.hex_7d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03488
import Theorems.hex_59.hex_28.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03489
import Theorems.hex_f7.hex_52.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03490
import Theorems.hex_60.hex_97.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03491
import Theorems.hex_6f.hex_2b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03492
import Theorems.hex_89.hex_87.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03493
import Theorems.hex_1a.hex_cf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03494
import Theorems.hex_12.hex_a9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03495
import Theorems.hex_3a.hex_f8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03496
import Theorems.hex_00.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03497
import Theorems.hex_42.hex_8f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03498
import Theorems.hex_7a.hex_6f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03499
import Theorems.hex_a0.hex_34.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03500

theorem solution (n : Nat)
    (hn : 46148248066457 < n) (hupper : n <= 52218819183697) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_49089785306293 : n ≤ 49089785306293 then
    if h_47537513014403 : n ≤ 47537513014403 then
      if h_46837729909261 : n ≤ 46837729909261 then
        if h_46491710860487 : n ≤ 46491710860487 then
          if h_46262452804739 : n ≤ 46262452804739 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03451 n (by omega) (by omega)
          else
            if h_46376940169613 : n ≤ 46376940169613 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03452 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03453 n (by omega) (by omega)
        else
          if h_46606765578403 : n ≤ 46606765578403 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03454 n (by omega) (by omega)
          else
            if h_46722105026503 : n ≤ 46722105026503 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03455 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03456 n (by omega) (by omega)
      else
        if h_47186324238331 : n ≤ 47186324238331 then
          if h_46953640933079 : n ≤ 46953640933079 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03457 n (by omega) (by omega)
          else
            if h_47069838806131 : n ≤ 47069838806131 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03458 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03459 n (by omega) (by omega)
        else
          if h_47303097941201 : n ≤ 47303097941201 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03460 n (by omega) (by omega)
          else
            if h_47420160628171 : n ≤ 47420160628171 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03461 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03462 n (by omega) (by omega)
    else
      if h_48247751288873 : n ≤ 48247751288873 then
        if h_47891315546869 : n ≤ 47891315546869 then
          if h_47655155816743 : n ≤ 47655155816743 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03463 n (by omega) (by omega)
          else
            if h_47773089754123 : n ≤ 47773089754123 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03464 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03465 n (by omega) (by omega)
        else
          if h_48009833917193 : n ≤ 48009833917193 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03466 n (by omega) (by omega)
          else
            if h_48128645589257 : n ≤ 48128645589257 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03467 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03468 n (by omega) (by omega)
      else
        if h_48606839838043 : n ≤ 48606839838043 then
          if h_48367151743439 : n ≤ 48367151743439 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03469 n (by omega) (by omega)
          else
            if h_48486847682771 : n ≤ 48486847682771 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03470 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03471 n (by omega) (by omega)
        else
          if h_48847715730313 : n ≤ 48847715730313 then
            if h_48727128942287 : n ≤ 48727128942287 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03472 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03473 n (by omega) (by omega)
          else
            if h_48968600938801 : n ≤ 48968600938801 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03474 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03475 n (by omega) (by omega)
  else
    if h_50567603444299 : n ≤ 50567603444299 then
      if h_49823215437557 : n ≤ 49823215437557 then
        if h_49455140775289 : n ≤ 49455140775289 then
          if h_49211269573121 : n ≤ 49211269573121 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03476 n (by omega) (by omega)
          else
            if h_49333054481449 : n ≤ 49333054481449 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03477 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03478 n (by omega) (by omega)
        else
          if h_49577529200501 : n ≤ 49577529200501 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03479 n (by omega) (by omega)
          else
            if h_49700220504643 : n ≤ 49700220504643 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03480 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03481 n (by omega) (by omega)
      else
        if h_50194029531091 : n ≤ 50194029531091 then
          if h_49946514750437 : n ≤ 49946514750437 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03482 n (by omega) (by omega)
          else
            if h_50070119196523 : n ≤ 50070119196523 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03483 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03484 n (by omega) (by omega)
        else
          if h_50318246511017 : n ≤ 50318246511017 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03485 n (by omega) (by omega)
          else
            if h_50442770895151 : n ≤ 50442770895151 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03486 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03487 n (by omega) (by omega)
    else
      if h_51323113043669 : n ≤ 51323113043669 then
        if h_50943957717463 : n ≤ 50943957717463 then
          if h_50692744921123 : n ≤ 50692744921123 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03488 n (by omega) (by omega)
          else
            if h_50818196090047 : n ≤ 50818196090047 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03489 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03490 n (by omega) (by omega)
        else
          if h_51070030571821 : n ≤ 51070030571821 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03491 n (by omega) (by omega)
          else
            if h_51196415423143 : n ≤ 51196415423143 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03492 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03493 n (by omega) (by omega)
      else
        if h_51705090270149 : n ≤ 51705090270149 then
          if h_51450124207439 : n ≤ 51450124207439 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03494 n (by omega) (by omega)
          else
            if h_51577449690317 : n ≤ 51577449690317 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03495 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03496 n (by omega) (by omega)
        else
          if h_51961319841757 : n ≤ 51961319841757 then
            if h_51833046726667 : n ≤ 51833046726667 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03497 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03498 n (by omega) (by omega)
          else
            if h_52089910398881 : n ≤ 52089910398881 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03499 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03500 n (by omega) (by omega)
