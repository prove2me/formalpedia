-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp151
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:19.420489+00:00
-- url     : https://prove2.me/submissions/8036a0c5-ffdb-4ff2-a730-91184c666590

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_87.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07493
import Theorems.hex_72.hex_0b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07494
import Theorems.hex_2d.hex_b9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07495
import Theorems.hex_02.hex_94.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07496
import Theorems.hex_19.hex_5c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07497
import Theorems.hex_a7.hex_3a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07498
import Theorems.hex_0c.hex_8d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07499
import Theorems.hex_a4.hex_fb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07500
import Theorems.hex_55.hex_5b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07501
import Theorems.hex_9a.hex_e3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07502
import Theorems.hex_af.hex_58.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07503
import Theorems.hex_4a.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07504
import Theorems.hex_66.hex_72.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07505
import Theorems.hex_07.hex_af.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07506
import Theorems.hex_56.hex_a5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07507
import Theorems.hex_68.hex_77.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07508
import Theorems.hex_5d.hex_d8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07509
import Theorems.hex_96.hex_37.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07510
import Theorems.hex_91.hex_48.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07511
import Theorems.hex_a5.hex_d5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07512
import Theorems.hex_1a.hex_50.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07513
import Theorems.hex_2b.hex_c6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07514
import Theorems.hex_5f.hex_ed.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07515
import Theorems.hex_19.hex_0f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07516
import Theorems.hex_8d.hex_47.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07517
import Theorems.hex_f4.hex_21.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07518
import Theorems.hex_51.hex_21.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07519
import Theorems.hex_ad.hex_e5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07520
import Theorems.hex_9d.hex_2a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07521
import Theorems.hex_03.hex_c6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07522
import Theorems.hex_9d.hex_c4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07523
import Theorems.hex_bd.hex_04.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07524
import Theorems.hex_d5.hex_19.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07525
import Theorems.hex_75.hex_2b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07526
import Theorems.hex_b6.hex_af.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07527
import Theorems.hex_4b.hex_6f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07528
import Theorems.hex_5a.hex_02.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07529
import Theorems.hex_5e.hex_a4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07530
import Theorems.hex_18.hex_8e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07531
import Theorems.hex_7a.hex_e2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07532
import Theorems.hex_37.hex_1e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07533
import Theorems.hex_34.hex_f2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07534
import Theorems.hex_ff.hex_19.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07535
import Theorems.hex_f0.hex_b5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07536
import Theorems.hex_d1.hex_1d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07537
import Theorems.hex_59.hex_e8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07538
import Theorems.hex_61.hex_b1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07539
import Theorems.hex_d7.hex_ef.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07540
import Theorems.hex_d4.hex_8a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07541

theorem solution (n : Nat)
    (hn : 3570765072310602017 < n) (hupper : n <= 4101353957833713881) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_3821468867205849841 : n ≤ 3821468867205849841 then
    if h_3693990827379184613 : n ≤ 3693990827379184613 then
      if h_3631855431089244077 : n ≤ 3631855431089244077 then
        if h_3601180673998905677 : n ≤ 3601180673998905677 then
          if h_3580874971542751217 : n ≤ 3580874971542751217 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07493 n (by omega) (by omega)
          else
            if h_3591013466299643983 : n ≤ 3591013466299643983 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07494 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07495 n (by omega) (by omega)
        else
          if h_3611376723584172703 : n ≤ 3611376723584172703 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07496 n (by omega) (by omega)
          else
            if h_3621601570184454917 : n ≤ 3621601570184454917 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07497 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07498 n (by omega) (by omega)
      else
        if h_3662791455418783801 : n ≤ 3662791455418783801 then
          if h_3642138253203282803 : n ≤ 3642138253203282803 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07499 n (by omega) (by omega)
          else
            if h_3652450258268085061 : n ≤ 3652450258268085061 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07500 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07501 n (by omega) (by omega)
        else
          if h_3673161905970365951 : n ≤ 3673161905970365951 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07502 n (by omega) (by omega)
          else
            if h_3683561729856932201 : n ≤ 3683561729856932201 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07503 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07504 n (by omega) (by omega)
    else
      if h_3757189074733535677 : n ≤ 3757189074733535677 then
        if h_3725455815980717219 : n ≤ 3725455815980717219 then
          if h_3704449592527837031 : n ≤ 3704449592527837031 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07505 n (by omega) (by omega)
          else
            if h_3714937848405194149 : n ≤ 3714937848405194149 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07506 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07507 n (by omega) (by omega)
        else
          if h_3736003697851175033 : n ≤ 3736003697851175033 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07508 n (by omega) (by omega)
          else
            if h_3746581394596659643 : n ≤ 3746581394596659643 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07509 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07510 n (by omega) (by omega)
      else
        if h_3789192782260672049 : n ≤ 3789192782260672049 then
          if h_3767826828546850919 : n ≤ 3767826828546850919 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07511 n (by omega) (by omega)
          else
            if h_3778494704476040371 : n ≤ 3778494704476040371 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07512 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07513 n (by omega) (by omega)
        else
          if h_3799921039737453199 : n ≤ 3799921039737453199 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07514 n (by omega) (by omega)
          else
            if h_3810679709599179631 : n ≤ 3810679709599179631 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07515 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07516 n (by omega) (by omega)
  else
    if h_3953346116319915437 : n ≤ 3953346116319915437 then
      if h_3886848294153990617 : n ≤ 3886848294153990617 then
        if h_3854019975329661019 : n ≤ 3854019975329661019 then
          if h_3832288530583691833 : n ≤ 3832288530583691833 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07517 n (by omega) (by omega)
          else
            if h_3843138882192514547 : n ≤ 3843138882192514547 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07518 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07519 n (by omega) (by omega)
        else
          if h_3864931855433976961 : n ≤ 3864931855433976961 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07520 n (by omega) (by omega)
          else
            if h_3875874647460515417 : n ≤ 3875874647460515417 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07521 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07522 n (by omega) (by omega)
      else
        if h_3919956339069847841 : n ≤ 3919956339069847841 then
          if h_3897853074319405987 : n ≤ 3897853074319405987 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07523 n (by omega) (by omega)
          else
            if h_3908889089512930139 : n ≤ 3908889089512930139 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07524 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07525 n (by omega) (by omega)
        else
          if h_3931054853049577717 : n ≤ 3931054853049577717 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07526 n (by omega) (by omega)
          else
            if h_3942184591351507073 : n ≤ 3942184591351507073 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07527 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07528 n (by omega) (by omega)
    else
      if h_4020981807124572733 : n ≤ 4020981807124572733 then
        if h_3987020570466092749 : n ≤ 3987020570466092749 then
          if h_3964539145520737481 : n ≤ 3964539145520737481 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07529 n (by omega) (by omega)
          else
            if h_3975763961230107467 : n ≤ 3975763961230107467 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07530 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07531 n (by omega) (by omega)
        else
          if h_3998308997887248659 : n ≤ 3998308997887248659 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07532 n (by omega) (by omega)
          else
            if h_4009629321942830767 : n ≤ 4009629321942830767 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07533 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07534 n (by omega) (by omega)
      else
        if h_4055232366304911353 : n ≤ 4055232366304911353 then
          if h_4032366385293322789 : n ≤ 4032366385293322789 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07535 n (by omega) (by omega)
          else
            if h_4043783196721318859 : n ≤ 4043783196721318859 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07536 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07537 n (by omega) (by omega)
        else
          if h_4078227994478000329 : n ≤ 4078227994478000329 then
            if h_4066713914416472233 : n ≤ 4066713914416472233 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07538 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07539 n (by omega) (by omega)
          else
            if h_4089774594457727839 : n ≤ 4089774594457727839 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07540 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07541 n (by omega) (by omega)
