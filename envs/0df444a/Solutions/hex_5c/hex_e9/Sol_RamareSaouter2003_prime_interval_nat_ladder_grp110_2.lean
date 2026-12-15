-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp110
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:55.543234+00:00
-- url     : https://prove2.me/submissions/afe3dac8-f68b-43b9-9551-0ae3dae0de08

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_c1.hex_ff.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05451
import Theorems.hex_c4.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05452
import Theorems.hex_4e.hex_2c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05453
import Theorems.hex_73.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05454
import Theorems.hex_3b.hex_df.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05455
import Theorems.hex_b6.hex_2f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05456
import Theorems.hex_71.hex_32.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05457
import Theorems.hex_73.hex_53.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05458
import Theorems.hex_6f.hex_68.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05459
import Theorems.hex_f7.hex_f0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05460
import Theorems.hex_60.hex_50.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05461
import Theorems.hex_2f.hex_af.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05462
import Theorems.hex_39.hex_38.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05463
import Theorems.hex_ac.hex_d5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05464
import Theorems.hex_d3.hex_84.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05465
import Theorems.hex_ac.hex_86.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05466
import Theorems.hex_02.hex_5e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05467
import Theorems.hex_dc.hex_65.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05468
import Theorems.hex_05.hex_00.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05469
import Theorems.hex_6b.hex_ad.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05470
import Theorems.hex_63.hex_ca.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05471
import Theorems.hex_ee.hex_3e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05472
import Theorems.hex_24.hex_aa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05473
import Theorems.hex_f3.hex_1d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05474
import Theorems.hex_eb.hex_19.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05475
import Theorems.hex_0e.hex_d7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05476
import Theorems.hex_c9.hex_52.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05477
import Theorems.hex_71.hex_2d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05478
import Theorems.hex_58.hex_85.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05479
import Theorems.hex_26.hex_58.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05480
import Theorems.hex_a1.hex_0d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05481
import Theorems.hex_f2.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05482
import Theorems.hex_7a.hex_a8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05483
import Theorems.hex_c1.hex_9a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05484
import Theorems.hex_09.hex_c3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05485
import Theorems.hex_98.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05486
import Theorems.hex_42.hex_4a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05487
import Theorems.hex_b2.hex_a5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05488
import Theorems.hex_39.hex_81.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05489
import Theorems.hex_15.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05490
import Theorems.hex_6f.hex_46.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05491
import Theorems.hex_99.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05492
import Theorems.hex_41.hex_3b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05493
import Theorems.hex_4d.hex_eb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05494
import Theorems.hex_bc.hex_5c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05495
import Theorems.hex_06.hex_56.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05496
import Theorems.hex_f5.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05497
import Theorems.hex_f6.hex_89.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05498
import Theorems.hex_c5.hex_13.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05499
import Theorems.hex_28.hex_4c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05500

theorem solution (n : Nat)
    (hn : 11105084835698311 < n) (hupper : n <= 12791132576439523) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_11918327077845589 : n ≤ 11918327077845589 then
    if h_11488268601564779 : n ≤ 11488268601564779 then
      if h_11295056903621003 : n ≤ 11295056903621003 then
        if h_11199668295031847 : n ≤ 11199668295031847 then
          if h_11136525245967911 : n ≤ 11136525245967911 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05451 n (by omega) (by omega)
          else
            if h_11168052579606961 : n ≤ 11168052579606961 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05452 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05453 n (by omega) (by omega)
        else
          if h_11231373839266729 : n ≤ 11231373839266729 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05454 n (by omega) (by omega)
          else
            if h_11263170046412971 : n ≤ 11263170046412971 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05455 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05456 n (by omega) (by omega)
      else
        if h_11391261550212667 : n ≤ 11391261550212667 then
          if h_11327033308903141 : n ≤ 11327033308903141 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05457 n (by omega) (by omega)
          else
            if h_11359103309327407 : n ≤ 11359103309327407 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05458 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05459 n (by omega) (by omega)
        else
          if h_11423509275653333 : n ≤ 11423509275653333 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05460 n (by omega) (by omega)
          else
            if h_11455851191666023 : n ≤ 11455851191666023 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05461 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05462 n (by omega) (by omega)
    else
      if h_11684788452337691 : n ≤ 11684788452337691 then
        if h_11586108261262621 : n ≤ 11586108261262621 then
          if h_11520788285753953 : n ≤ 11520788285753953 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05463 n (by omega) (by omega)
          else
            if h_11553402084369217 : n ≤ 11553402084369217 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05464 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05465 n (by omega) (by omega)
        else
          if h_11618906151937753 : n ≤ 11618906151937753 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05466 n (by omega) (by omega)
          else
            if h_11651799192506411 : n ≤ 11651799192506411 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05467 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05468 n (by omega) (by omega)
      else
        if h_11784310677314101 : n ≤ 11784310677314101 then
          if h_11717867857324241 : n ≤ 11717867857324241 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05469 n (by omega) (by omega)
          else
            if h_11751042155252227 : n ≤ 11751042155252227 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05470 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05471 n (by omega) (by omega)
        else
          if h_11851131615092417 : n ≤ 11851131615092417 then
            if h_11817675577259603 : n ≤ 11817675577259603 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05472 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05473 n (by omega) (by omega)
          else
            if h_11884683581065039 : n ≤ 11884683581065039 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05474 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05475 n (by omega) (by omega)
  else
    if h_12329575047798641 : n ≤ 12329575047798641 then
      if h_12122209220682163 : n ≤ 12122209220682163 then
        if h_12019834055951237 : n ≤ 12019834055951237 then
          if h_11952060974722801 : n ≤ 11952060974722801 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05476 n (by omega) (by omega)
          else
            if h_11985898605954817 : n ≤ 11985898605954817 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05477 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05478 n (by omega) (by omega)
        else
          if h_12053864912572493 : n ≤ 12053864912572493 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05479 n (by omega) (by omega)
          else
            if h_12087992908706437 : n ≤ 12087992908706437 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05480 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05481 n (by omega) (by omega)
      else
        if h_12225447518006809 : n ≤ 12225447518006809 then
          if h_12156529249460551 : n ≤ 12156529249460551 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05482 n (by omega) (by omega)
          else
            if h_12190943055554077 : n ≤ 12190943055554077 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05483 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05484 n (by omega) (by omega)
        else
          if h_12260056995160591 : n ≤ 12260056995160591 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05485 n (by omega) (by omega)
          else
            if h_12294768613154813 : n ≤ 12294768613154813 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05486 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05487 n (by omega) (by omega)
    else
      if h_12540491171345243 : n ≤ 12540491171345243 then
        if h_12434589504165061 : n ≤ 12434589504165061 then
          if h_12364482490725713 : n ≤ 12364482490725713 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05488 n (by omega) (by omega)
          else
            if h_12399485610444817 : n ≤ 12399485610444817 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05489 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05490 n (by omega) (by omega)
        else
          if h_12469788344770721 : n ≤ 12469788344770721 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05491 n (by omega) (by omega)
          else
            if h_12505091069916751 : n ≤ 12505091069916751 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05492 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05493 n (by omega) (by omega)
      else
        if h_12647299834427057 : n ≤ 12647299834427057 then
          if h_12575993570650463 : n ≤ 12575993570650463 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05494 n (by omega) (by omega)
          else
            if h_12611593090518953 : n ≤ 12611593090518953 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05495 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05496 n (by omega) (by omega)
        else
          if h_12719009546562989 : n ≤ 12719009546562989 then
            if h_12683107051351889 : n ≤ 12683107051351889 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05497 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05498 n (by omega) (by omega)
          else
            if h_12755019715422857 : n ≤ 12755019715422857 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05499 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05500 n (by omega) (by omega)
