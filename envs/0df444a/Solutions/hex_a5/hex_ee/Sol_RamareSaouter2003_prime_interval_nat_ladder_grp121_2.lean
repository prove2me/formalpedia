-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp121
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:34.529771+00:00
-- url     : https://prove2.me/submissions/de17d25c-e718-407b-8e94-c93942933657

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_78.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06001
import Theorems.hex_79.hex_b7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06002
import Theorems.hex_96.hex_8a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06003
import Theorems.hex_a3.hex_72.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06004
import Theorems.hex_b2.hex_32.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06005
import Theorems.hex_27.hex_d1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06006
import Theorems.hex_d7.hex_f0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06007
import Theorems.hex_09.hex_7c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06008
import Theorems.hex_f6.hex_86.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06009
import Theorems.hex_ae.hex_0e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06010
import Theorems.hex_30.hex_43.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06011
import Theorems.hex_8f.hex_cb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06012
import Theorems.hex_c3.hex_54.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06013
import Theorems.hex_02.hex_46.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06014
import Theorems.hex_84.hex_21.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06015
import Theorems.hex_b1.hex_d2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06016
import Theorems.hex_c6.hex_52.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06017
import Theorems.hex_32.hex_47.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06018
import Theorems.hex_ee.hex_b3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06019
import Theorems.hex_97.hex_28.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06020
import Theorems.hex_d9.hex_ca.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06021
import Theorems.hex_38.hex_a9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06022
import Theorems.hex_0e.hex_2a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06023
import Theorems.hex_45.hex_a2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06024
import Theorems.hex_e2.hex_39.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06025
import Theorems.hex_f4.hex_8d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06026
import Theorems.hex_8f.hex_88.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06027
import Theorems.hex_e4.hex_12.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06028
import Theorems.hex_e4.hex_f1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06029
import Theorems.hex_9d.hex_ca.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06030
import Theorems.hex_b0.hex_90.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06031
import Theorems.hex_66.hex_d9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06032
import Theorems.hex_08.hex_04.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06033
import Theorems.hex_39.hex_e1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06034
import Theorems.hex_2a.hex_26.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06035
import Theorems.hex_33.hex_0b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06036
import Theorems.hex_31.hex_6e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06037
import Theorems.hex_af.hex_99.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06038
import Theorems.hex_b4.hex_a6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06039
import Theorems.hex_4b.hex_5d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06040
import Theorems.hex_a6.hex_cf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06041
import Theorems.hex_81.hex_b3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06042
import Theorems.hex_07.hex_82.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06043
import Theorems.hex_86.hex_49.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06044
import Theorems.hex_fb.hex_ab.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06045
import Theorems.hex_01.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06046
import Theorems.hex_44.hex_47.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06047
import Theorems.hex_6f.hex_83.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06048
import Theorems.hex_74.hex_72.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06049
import Theorems.hex_df.hex_6a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06050

theorem solution (n : Nat)
    (hn : 52577951070072157 < n) (hupper : n <= 60561120261956563) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_56428513919421041 : n ≤ 56428513919421041 then
    if h_54392299010722991 : n ≤ 54392299010722991 then
      if h_53477414688654857 : n ≤ 53477414688654857 then
        if h_53025777360101759 : n ≤ 53025777360101759 then
          if h_52726796894342843 : n ≤ 52726796894342843 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06001 n (by omega) (by omega)
          else
            if h_52876078455825899 : n ≤ 52876078455825899 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06002 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06003 n (by omega) (by omega)
        else
          if h_53175883887989293 : n ≤ 53175883887989293 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06004 n (by omega) (by omega)
          else
            if h_53326433977140613 : n ≤ 53326433977140613 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06005 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06006 n (by omega) (by omega)
      else
        if h_53932916627179679 : n ≤ 53932916627179679 then
          if h_53628821449286231 : n ≤ 53628821449286231 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06007 n (by omega) (by omega)
          else
            if h_53780660702174533 : n ≤ 53780660702174533 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06008 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06009 n (by omega) (by omega)
        else
          if h_54085601268077683 : n ≤ 54085601268077683 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06010 n (by omega) (by omega)
          else
            if h_54238733692130123 : n ≤ 54238733692130123 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06011 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06012 n (by omega) (by omega)
    else
      if h_55322792498411287 : n ≤ 55322792498411287 then
        if h_54855586128093547 : n ≤ 54855586128093547 then
          if h_54546296299700999 : n ≤ 54546296299700999 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06013 n (by omega) (by omega)
          else
            if h_54700727833017263 : n ≤ 54700727833017263 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06014 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06015 n (by omega) (by omega)
        else
          if h_55010880979776481 : n ≤ 55010880979776481 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06016 n (by omega) (by omega)
          else
            if h_55166608605846989 : n ≤ 55166608605846989 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06017 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06018 n (by omega) (by omega)
      else
        if h_55793991486993517 : n ≤ 55793991486993517 then
          if h_55479396413360347 : n ≤ 55479396413360347 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06019 n (by omega) (by omega)
          else
            if h_55636467940155787 : n ≤ 55636467940155787 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06020 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06021 n (by omega) (by omega)
        else
          if h_56110365352782479 : n ≤ 56110365352782479 then
            if h_55951954053380713 : n ≤ 55951954053380713 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06022 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06023 n (by omega) (by omega)
          else
            if h_56269226393770583 : n ≤ 56269226393770583 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06024 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06025 n (by omega) (by omega)
  else
    if h_58375737745647239 : n ≤ 58375737745647239 then
      if h_57393848900910941 : n ≤ 57393848900910941 then
        if h_56909121478454177 : n ≤ 56909121478454177 then
          if h_56588276864530459 : n ≤ 56588276864530459 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06026 n (by omega) (by omega)
          else
            if h_56748468587268191 : n ≤ 56748468587268191 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06027 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06028 n (by omega) (by omega)
        else
          if h_57070235567706079 : n ≤ 57070235567706079 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06029 n (by omega) (by omega)
          else
            if h_57231815185609247 : n ≤ 57231815185609247 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06030 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06031 n (by omega) (by omega)
      else
        if h_57882721151232463 : n ≤ 57882721151232463 then
          if h_57556345797900017 : n ≤ 57556345797900017 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06032 n (by omega) (by omega)
          else
            if h_57719302569553283 : n ≤ 57719302569553283 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06033 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06034 n (by omega) (by omega)
        else
          if h_58046602533919211 : n ≤ 58046602533919211 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06035 n (by omega) (by omega)
          else
            if h_58210945729214483 : n ≤ 58210945729214483 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06036 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06037 n (by omega) (by omega)
    else
      if h_59374392990986273 : n ≤ 59374392990986273 then
        if h_58872946302308689 : n ≤ 58872946302308689 then
          if h_58541015779712357 : n ≤ 58541015779712357 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06038 n (by omega) (by omega)
          else
            if h_58706736286370239 : n ≤ 58706736286370239 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06039 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06040 n (by omega) (by omega)
        else
          if h_59039622076944661 : n ≤ 59039622076944661 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06041 n (by omega) (by omega)
          else
            if h_59206768533626341 : n ≤ 59206768533626341 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06042 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06043 n (by omega) (by omega)
      else
        if h_59880120478234241 : n ≤ 59880120478234241 then
          if h_59542496911433101 : n ≤ 59542496911433101 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06044 n (by omega) (by omega)
          else
            if h_59711062332382063 : n ≤ 59711062332382063 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06045 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06046 n (by omega) (by omega)
        else
          if h_60219644331953987 : n ≤ 60219644331953987 then
            if h_60049656314080019 : n ≤ 60049656314080019 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06047 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06048 n (by omega) (by omega)
          else
            if h_60390142923918239 : n ≤ 60390142923918239 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06049 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06050 n (by omega) (by omega)
