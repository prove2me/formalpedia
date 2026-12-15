-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_sgrp2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:56.323635+00:00
-- url     : https://prove2.me/submissions/4def3b16-00b7-403e-b886-32032d1f97cd

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_22.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp045
import Theorems.hex_64.hex_94.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp046
import Theorems.hex_45.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp047
import Theorems.hex_52.hex_5e.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp048
import Theorems.hex_c0.hex_79.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp049
import Theorems.hex_ae.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp050
import Theorems.hex_55.hex_0a.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp051
import Theorems.hex_ab.hex_68.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp052
import Theorems.hex_81.hex_61.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp053
import Theorems.hex_ed.hex_bc.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp054
import Theorems.hex_54.hex_13.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp055
import Theorems.hex_29.hex_79.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp056
import Theorems.hex_97.hex_6c.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp057
import Theorems.hex_f3.hex_90.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp058
import Theorems.hex_61.hex_43.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp059
import Theorems.hex_47.hex_bf.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp060
import Theorems.hex_c5.hex_1f.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp061
import Theorems.hex_40.hex_e9.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp062
import Theorems.hex_c9.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp063
import Theorems.hex_de.hex_43.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp064
import Theorems.hex_aa.hex_c3.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp065
import Theorems.hex_9e.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp066
import Theorems.hex_e2.hex_9f.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp067
import Theorems.hex_c4.hex_05.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp068
import Theorems.hex_be.hex_20.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp069
import Theorems.hex_57.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp070
import Theorems.hex_a7.hex_99.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp071
import Theorems.hex_8f.hex_c9.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp072
import Theorems.hex_27.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp073
import Theorems.hex_88.hex_03.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp074
import Theorems.hex_dc.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp075
import Theorems.hex_68.hex_03.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp076
import Theorems.hex_82.hex_ec.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp077
import Theorems.hex_70.hex_c6.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp078
import Theorems.hex_2d.hex_63.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp079
import Theorems.hex_c3.hex_9d.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp080
import Theorems.hex_84.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp081
import Theorems.hex_d4.hex_59.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp082
import Theorems.hex_47.hex_1e.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp083
import Theorems.hex_9f.hex_22.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp084
import Theorems.hex_e4.hex_11.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp085
import Theorems.hex_4e.hex_ca.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp086
import Theorems.hex_83.hex_64.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp087
import Theorems.hex_5b.hex_ba.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp088

theorem solution (n : Nat)
    (hn : 2082320379773 < n) (hupper : n <= 570899461905341) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_31852221937607 : n ≤ 31852221937607 then
    if h_8179930630579 : n ≤ 8179930630579 then
      if h_3896894525047 : n ≤ 3896894525047 then
        if h_2681425988221 : n ≤ 2681425988221 then
          if h_2363065123879 : n ≤ 2363065123879 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp045 n (by omega) (by omega)
          else
            exact RamareSaouter2003.prime_interval_nat_ladder_grp046 n (by omega) (by omega)
        else
          if h_3042386133557 : n ≤ 3042386133557 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp047 n (by omega) (by omega)
          else
            if h_3443870585447 : n ≤ 3443870585447 then
              exact RamareSaouter2003.prime_interval_nat_ladder_grp048 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_grp049 n (by omega) (by omega)
      else
        if h_5645912403713 : n ≤ 5645912403713 then
          if h_4409511496801 : n ≤ 4409511496801 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp050 n (by omega) (by omega)
          else
            if h_4989560667149 : n ≤ 4989560667149 then
              exact RamareSaouter2003.prime_interval_nat_ladder_grp051 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_grp052 n (by omega) (by omega)
        else
          if h_6388603926769 : n ≤ 6388603926769 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp053 n (by omega) (by omega)
          else
            if h_7228992803521 : n ≤ 7228992803521 then
              exact RamareSaouter2003.prime_interval_nat_ladder_grp054 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_grp055 n (by omega) (by omega)
    else
      if h_15174303375743 : n ≤ 15174303375743 then
        if h_10473534734783 : n ≤ 10473534734783 then
          if h_9255959571041 : n ≤ 9255959571041 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp056 n (by omega) (by omega)
          else
            exact RamareSaouter2003.prime_interval_nat_ladder_grp057 n (by omega) (by omega)
        else
          if h_11851275819517 : n ≤ 11851275819517 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp058 n (by omega) (by omega)
          else
            if h_13410251849639 : n ≤ 13410251849639 then
              exact RamareSaouter2003.prime_interval_nat_ladder_grp059 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_grp060 n (by omega) (by omega)
      else
        if h_21984887510237 : n ≤ 21984887510237 then
          if h_17170407053213 : n ≤ 17170407053213 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp061 n (by omega) (by omega)
          else
            if h_19429088181631 : n ≤ 19429088181631 then
              exact RamareSaouter2003.prime_interval_nat_ladder_grp062 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_grp063 n (by omega) (by omega)
        else
          if h_24876889450507 : n ≤ 24876889450507 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp064 n (by omega) (by omega)
          else
            if h_28149319776593 : n ≤ 28149319776593 then
              exact RamareSaouter2003.prime_interval_nat_ladder_grp065 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_grp066 n (by omega) (by omega)
  else
    if h_124030886084041 : n ≤ 124030886084041 then
      if h_59087943554933 : n ≤ 59087943554933 then
        if h_40783396349303 : n ≤ 40783396349303 then
          if h_36042222348907 : n ≤ 36042222348907 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp067 n (by omega) (by omega)
          else
            exact RamareSaouter2003.prime_interval_nat_ladder_grp068 n (by omega) (by omega)
        else
          if h_46148248066457 : n ≤ 46148248066457 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp069 n (by omega) (by omega)
          else
            if h_52218819183697 : n ≤ 52218819183697 then
              exact RamareSaouter2003.prime_interval_nat_ladder_grp070 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_grp071 n (by omega) (by omega)
      else
        if h_85608001936621 : n ≤ 85608001936621 then
          if h_66860666865847 : n ≤ 66860666865847 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp072 n (by omega) (by omega)
          else
            if h_75655853035559 : n ≤ 75655853035559 then
              exact RamareSaouter2003.prime_interval_nat_ladder_grp073 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_grp074 n (by omega) (by omega)
        else
          if h_96869306228069 : n ≤ 96869306228069 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp075 n (by omega) (by omega)
          else
            if h_109611978750817 : n ≤ 109611978750817 then
              exact RamareSaouter2003.prime_interval_nat_ladder_grp076 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_grp077 n (by omega) (by omega)
    else
      if h_244566045604369 : n ≤ 244566045604369 then
        if h_160082286934001 : n ≤ 160082286934001 then
          if h_140346528528637 : n ≤ 140346528528637 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp078 n (by omega) (by omega)
          else
            exact RamareSaouter2003.prime_interval_nat_ladder_grp079 n (by omega) (by omega)
        else
          if h_184372641394199 : n ≤ 184372641394199 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp080 n (by omega) (by omega)
          else
            if h_212343815514223 : n ≤ 212343815514223 then
              exact RamareSaouter2003.prime_interval_nat_ladder_grp081 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_grp082 n (by omega) (by omega)
      else
        if h_373647047298709 : n ≤ 373647047298709 then
          if h_281681085386551 : n ≤ 281681085386551 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp083 n (by omega) (by omega)
          else
            if h_324415616742421 : n ≤ 324415616742421 then
              exact RamareSaouter2003.prime_interval_nat_ladder_grp084 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_grp085 n (by omega) (by omega)
        else
          if h_430355186223233 : n ≤ 430355186223233 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp086 n (by omega) (by omega)
          else
            if h_495672413417261 : n ≤ 495672413417261 then
              exact RamareSaouter2003.prime_interval_nat_ladder_grp087 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_grp088 n (by omega) (by omega)
