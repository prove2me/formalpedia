-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp072
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:13:33.471062+00:00
-- url     : https://prove2.me/submissions/cdc478d0-4b78-4c41-b855-caabe1549370

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_52.hex_30.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03551
import Theorems.hex_fc.hex_ce.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03552
import Theorems.hex_f0.hex_62.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03553
import Theorems.hex_2c.hex_22.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03554
import Theorems.hex_c3.hex_c8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03555
import Theorems.hex_6c.hex_eb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03556
import Theorems.hex_08.hex_cd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03557
import Theorems.hex_38.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03558
import Theorems.hex_11.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03559
import Theorems.hex_f9.hex_bf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03560
import Theorems.hex_10.hex_32.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03561
import Theorems.hex_e9.hex_f3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03562
import Theorems.hex_bf.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03563
import Theorems.hex_f1.hex_be.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03564
import Theorems.hex_a0.hex_d2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03565
import Theorems.hex_cb.hex_15.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03566
import Theorems.hex_6f.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03567
import Theorems.hex_26.hex_cc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03568
import Theorems.hex_40.hex_c7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03569
import Theorems.hex_68.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03570
import Theorems.hex_db.hex_4a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03571
import Theorems.hex_40.hex_48.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03572
import Theorems.hex_c9.hex_c5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03573
import Theorems.hex_bd.hex_4d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03574
import Theorems.hex_bc.hex_fe.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03575
import Theorems.hex_8a.hex_e9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03576
import Theorems.hex_1b.hex_ac.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03577
import Theorems.hex_1c.hex_5c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03578
import Theorems.hex_1b.hex_f5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03579
import Theorems.hex_c9.hex_7b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03580
import Theorems.hex_b3.hex_e7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03581
import Theorems.hex_74.hex_8b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03582
import Theorems.hex_45.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03583
import Theorems.hex_99.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03584
import Theorems.hex_69.hex_32.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03585
import Theorems.hex_45.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03586
import Theorems.hex_c3.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03587
import Theorems.hex_84.hex_98.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03588
import Theorems.hex_54.hex_0a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03589
import Theorems.hex_21.hex_c4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03590
import Theorems.hex_0c.hex_37.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03591
import Theorems.hex_97.hex_b0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03592
import Theorems.hex_d8.hex_a1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03593
import Theorems.hex_c0.hex_ca.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03594
import Theorems.hex_0c.hex_45.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03595
import Theorems.hex_62.hex_7b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03596
import Theorems.hex_d9.hex_30.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03597
import Theorems.hex_fd.hex_bc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03598
import Theorems.hex_94.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03599
import Theorems.hex_b9.hex_72.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03600

theorem solution (n : Nat)
    (hn : 59087943554933 < n) (hupper : n <= 66860666865847) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_62854270418521 : n ≤ 62854270418521 then
    if h_60866750167681 : n ≤ 60866750167681 then
      if h_59970752023639 : n ≤ 59970752023639 then
        if h_59527711282321 : n ≤ 59527711282321 then
          if h_59234170625489 : n ≤ 59234170625489 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03551 n (by omega) (by omega)
          else
            if h_59380759569431 : n ≤ 59380759569431 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03552 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03553 n (by omega) (by omega)
        else
          if h_59675026662019 : n ≤ 59675026662019 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03554 n (by omega) (by omega)
          else
            if h_59822706608369 : n ≤ 59822706608369 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03555 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03556 n (by omega) (by omega)
      else
        if h_60417090138463 : n ≤ 60417090138463 then
          if h_60119163812219 : n ≤ 60119163812219 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03557 n (by omega) (by omega)
          else
            if h_60267942880861 : n ≤ 60267942880861 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03558 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03559 n (by omega) (by omega)
        else
          if h_60566606495957 : n ≤ 60566606495957 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03560 n (by omega) (by omega)
          else
            if h_60716492867221 : n ≤ 60716492867221 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03561 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03562 n (by omega) (by omega)
    else
      if h_61776135048581 : n ≤ 61776135048581 then
        if h_61319756835331 : n ≤ 61319756835331 then
          if h_61017379315331 : n ≤ 61017379315331 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03563 n (by omega) (by omega)
          else
            if h_61168381230403 : n ≤ 61168381230403 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03564 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03565 n (by omega) (by omega)
        else
          if h_61471507054987 : n ≤ 61471507054987 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03566 n (by omega) (by omega)
          else
            if h_61623632816201 : n ≤ 61623632816201 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03567 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03568 n (by omega) (by omega)
      else
        if h_62235909901003 : n ≤ 62235909901003 then
          if h_61929014683841 : n ≤ 61929014683841 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03569 n (by omega) (by omega)
          else
            if h_62082272655911 : n ≤ 62082272655911 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03570 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03571 n (by omega) (by omega)
        else
          if h_62544325966961 : n ≤ 62544325966961 then
            if h_62389927357741 : n ≤ 62389927357741 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03572 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03573 n (by omega) (by omega)
          else
            if h_62699106672121 : n ≤ 62699106672121 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03574 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03575 n (by omega) (by omega)
  else
    if h_64746460011061 : n ≤ 64746460011061 then
      if h_63793350015377 : n ≤ 63793350015377 then
        if h_63322069397201 : n ≤ 63322069397201 then
          if h_63009818154097 : n ≤ 63009818154097 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03576 n (by omega) (by omega)
          else
            if h_63165750829453 : n ≤ 63165750829453 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03577 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03578 n (by omega) (by omega)
        else
          if h_63478774812097 : n ≤ 63478774812097 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03579 n (by omega) (by omega)
          else
            if h_63635868031607 : n ≤ 63635868031607 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03580 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03581 n (by omega) (by omega)
      else
        if h_64268138184829 : n ≤ 64268138184829 then
          if h_63951221725481 : n ≤ 63951221725481 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03582 n (by omega) (by omega)
          else
            if h_64109484126409 : n ≤ 64109484126409 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03583 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03584 n (by omega) (by omega)
        else
          if h_64427184870203 : n ≤ 64427184870203 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03585 n (by omega) (by omega)
          else
            if h_64586625154349 : n ≤ 64586625154349 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03586 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03587 n (by omega) (by omega)
    else
      if h_65713810028327 : n ≤ 65713810028327 then
        if h_65228341793803 : n ≤ 65228341793803 then
          if h_64906690416899 : n ≤ 64906690416899 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03588 n (by omega) (by omega)
          else
            if h_65067317350697 : n ≤ 65067317350697 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03589 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03590 n (by omega) (by omega)
        else
          if h_65389764729973 : n ≤ 65389764729973 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03591 n (by omega) (by omega)
          else
            if h_65551587145171 : n ≤ 65551587145171 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03592 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03593 n (by omega) (by omega)
      else
        if h_66202891406887 : n ≤ 66202891406887 then
          if h_65876434370287 : n ≤ 65876434370287 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03594 n (by omega) (by omega)
          else
            if h_66039461164507 : n ≤ 66039461164507 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03595 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03596 n (by omega) (by omega)
        else
          if h_66530966233031 : n ≤ 66530966233031 then
            if h_66366726096217 : n ≤ 66366726096217 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03597 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03598 n (by omega) (by omega)
          else
            if h_66695612820983 : n ≤ 66695612820983 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03599 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03600 n (by omega) (by omega)
