-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp141
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:20.115732+00:00
-- url     : https://prove2.me/submissions/9debcaec-b4fa-4b38-afcc-75606acd1f76

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_3e.hex_08.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07001
import Theorems.hex_7e.hex_ed.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07002
import Theorems.hex_94.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07003
import Theorems.hex_89.hex_8d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07004
import Theorems.hex_8e.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07005
import Theorems.hex_55.hex_3c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07006
import Theorems.hex_31.hex_cb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07007
import Theorems.hex_60.hex_b9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07008
import Theorems.hex_d3.hex_49.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07009
import Theorems.hex_f4.hex_e8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07010
import Theorems.hex_bd.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07011
import Theorems.hex_c8.hex_c7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07012
import Theorems.hex_c3.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07013
import Theorems.hex_07.hex_96.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07014
import Theorems.hex_2b.hex_2b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07015
import Theorems.hex_38.hex_f8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07016
import Theorems.hex_2f.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07017
import Theorems.hex_45.hex_c3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07018
import Theorems.hex_12.hex_d4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07019
import Theorems.hex_c6.hex_ac.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07020
import Theorems.hex_bf.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07021
import Theorems.hex_b3.hex_a0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07022
import Theorems.hex_e5.hex_f5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07023
import Theorems.hex_a0.hex_21.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07024
import Theorems.hex_9e.hex_a8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07025
import Theorems.hex_c4.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07026
import Theorems.hex_df.hex_5b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07027
import Theorems.hex_23.hex_ce.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07028
import Theorems.hex_88.hex_db.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07029
import Theorems.hex_45.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07030
import Theorems.hex_6d.hex_20.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07031
import Theorems.hex_a2.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07032
import Theorems.hex_07.hex_24.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07033
import Theorems.hex_6d.hex_ed.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07034
import Theorems.hex_34.hex_61.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07035
import Theorems.hex_94.hex_f3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07036
import Theorems.hex_9a.hex_eb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07037
import Theorems.hex_10.hex_98.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07038
import Theorems.hex_db.hex_d9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07039
import Theorems.hex_b1.hex_26.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07040
import Theorems.hex_ff.hex_80.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07041
import Theorems.hex_62.hex_38.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07042
import Theorems.hex_dd.hex_66.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07043
import Theorems.hex_3f.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07044
import Theorems.hex_40.hex_15.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07045
import Theorems.hex_0c.hex_31.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07046
import Theorems.hex_76.hex_4b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07047
import Theorems.hex_99.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07048
import Theorems.hex_9a.hex_94.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07049
import Theorems.hex_10.hex_26.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07050

theorem solution (n : Nat)
    (hn : 888481536827254001 < n) (hupper : n <= 1023391151980165547) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_953553629797611407 : n ≤ 953553629797611407 then
    if h_919142588346435403 : n ≤ 919142588346435403 then
      if h_903682030545619223 : n ≤ 903682030545619223 then
        if h_896049529144866959 : n ≤ 896049529144866959 then
          if h_890997021386658443 : n ≤ 890997021386658443 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07001 n (by omega) (by omega)
          else
            if h_893519706882204343 : n ≤ 893519706882204343 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07002 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07003 n (by omega) (by omega)
        else
          if h_898586499457952813 : n ≤ 898586499457952813 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07004 n (by omega) (by omega)
          else
            if h_901130659602714539 : n ≤ 901130659602714539 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07005 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07006 n (by omega) (by omega)
      else
        if h_911379565312494599 : n ≤ 911379565312494599 then
          if h_906240616214392007 : n ≤ 906240616214392007 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07007 n (by omega) (by omega)
          else
            if h_908806460438824391 : n ≤ 908806460438824391 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07008 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07009 n (by omega) (by omega)
        else
          if h_913959898430263871 : n ≤ 913959898430263871 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07010 n (by omega) (by omega)
          else
            if h_916547578399028567 : n ≤ 916547578399028567 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07011 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07012 n (by omega) (by omega)
    else
      if h_934867519326371651 : n ≤ 934867519326371651 then
        if h_926971757385493429 : n ≤ 926971757385493429 then
          if h_921744955304889049 : n ≤ 921744955304889049 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07013 n (by omega) (by omega)
          else
            if h_924354666037514423 : n ≤ 924354666037514423 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07014 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07015 n (by omega) (by omega)
        else
          if h_929596287234431381 : n ≤ 929596287234431381 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07016 n (by omega) (by omega)
          else
            if h_932228173111615511 : n ≤ 932228173111615511 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07017 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07018 n (by omega) (by omega)
      else
        if h_942830663232420643 : n ≤ 942830663232420643 then
          if h_937514415367271993 : n ≤ 937514415367271993 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07019 n (by omega) (by omega)
          else
            if h_940168757031926137 : n ≤ 940168757031926137 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07020 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07021 n (by omega) (by omega)
        else
          if h_948176929310435017 : n ≤ 948176929310435017 then
            if h_945500058282143579 : n ≤ 945500058282143579 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07022 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07023 n (by omega) (by omega)
          else
            if h_950861484815253043 : n ≤ 950861484815253043 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07024 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07025 n (by omega) (by omega)
  else
    if h_986459732597779217 : n ≤ 986459732597779217 then
      if h_969867175623724759 : n ≤ 969867175623724759 then
        if h_961675758172387253 : n ≤ 961675758172387253 then
          if h_956253310241527159 : n ≤ 956253310241527159 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07026 n (by omega) (by omega)
          else
            if h_958960749502315949 : n ≤ 958960749502315949 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07027 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07028 n (by omega) (by omega)
        else
          if h_964398464224085533 : n ≤ 964398464224085533 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07029 n (by omega) (by omega)
          else
            if h_967128966595397941 : n ≤ 967128966595397941 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07030 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07031 n (by omega) (by omega)
      else
        if h_978128209754444873 : n ≤ 978128209754444873 then
          if h_972612977354178619 : n ≤ 972612977354178619 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07032 n (by omega) (by omega)
          else
            if h_975366670155476999 : n ≤ 975366670155476999 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07033 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07034 n (by omega) (by omega)
        else
          if h_980897440351610909 : n ≤ 980897440351610909 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07035 n (by omega) (by omega)
          else
            if h_983674647998656781 : n ≤ 983674647998656781 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07036 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07037 n (by omega) (by omega)
    else
      if h_1003336395009361117 : n ≤ 1003336395009361117 then
        if h_994862355713531519 : n ≤ 994862355713531519 then
          if h_989252690923254281 : n ≤ 989252690923254281 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07038 n (by omega) (by omega)
          else
            if h_992053563735813287 : n ≤ 992053563735813287 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07039 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07040 n (by omega) (by omega)
        else
          if h_997679115652198321 : n ≤ 997679115652198321 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07041 n (by omega) (by omega)
          else
            if h_1000503674488476451 : n ≤ 1000503674488476451 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07042 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07043 n (by omega) (by omega)
      else
        if h_1011882767536212133 : n ≤ 1011882767536212133 then
          if h_1006177142367918473 : n ≤ 1006177142367918473 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07044 n (by omega) (by omega)
          else
            if h_1009025915490581419 : n ≤ 1009025915490581419 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07045 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07046 n (by omega) (by omega)
        else
          if h_1017620721023875963 : n ≤ 1017620721023875963 then
            if h_1014747711852089993 : n ≤ 1014747711852089993 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07047 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07048 n (by omega) (by omega)
          else
            if h_1020501884921472511 : n ≤ 1020501884921472511 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07049 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07050 n (by omega) (by omega)
