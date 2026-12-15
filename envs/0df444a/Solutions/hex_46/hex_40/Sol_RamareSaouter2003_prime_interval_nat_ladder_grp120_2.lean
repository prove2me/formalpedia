-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp120
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:34.638299+00:00
-- url     : https://prove2.me/submissions/059cea1d-f661-4698-8a28-db0040803753

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_e2.hex_ec.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05951
import Theorems.hex_2b.hex_c6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05952
import Theorems.hex_e9.hex_62.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05953
import Theorems.hex_17.hex_5b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05954
import Theorems.hex_94.hex_b6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05955
import Theorems.hex_76.hex_01.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05956
import Theorems.hex_6d.hex_5d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05957
import Theorems.hex_9a.hex_5e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05958
import Theorems.hex_2e.hex_83.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05959
import Theorems.hex_41.hex_eb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05960
import Theorems.hex_5d.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05961
import Theorems.hex_ac.hex_4b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05962
import Theorems.hex_e2.hex_38.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05963
import Theorems.hex_30.hex_c6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05964
import Theorems.hex_12.hex_4b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05965
import Theorems.hex_44.hex_79.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05966
import Theorems.hex_6c.hex_ba.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05967
import Theorems.hex_a6.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05968
import Theorems.hex_35.hex_06.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05969
import Theorems.hex_00.hex_c7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05970
import Theorems.hex_07.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05971
import Theorems.hex_d6.hex_80.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05972
import Theorems.hex_92.hex_d1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05973
import Theorems.hex_4c.hex_5e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05974
import Theorems.hex_b6.hex_d3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05975
import Theorems.hex_e7.hex_7c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05976
import Theorems.hex_e1.hex_2b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05977
import Theorems.hex_b4.hex_e7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05978
import Theorems.hex_be.hex_f5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05979
import Theorems.hex_20.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05980
import Theorems.hex_22.hex_89.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05981
import Theorems.hex_0a.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05982
import Theorems.hex_f0.hex_1d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05983
import Theorems.hex_da.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05984
import Theorems.hex_57.hex_c8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05985
import Theorems.hex_ce.hex_d8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05986
import Theorems.hex_f0.hex_d5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05987
import Theorems.hex_28.hex_61.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05988
import Theorems.hex_b4.hex_7e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05989
import Theorems.hex_b1.hex_86.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05990
import Theorems.hex_ef.hex_93.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05991
import Theorems.hex_68.hex_fc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05992
import Theorems.hex_23.hex_9e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05993
import Theorems.hex_16.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05994
import Theorems.hex_4a.hex_ff.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05995
import Theorems.hex_6f.hex_a0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05996
import Theorems.hex_3e.hex_3d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05997
import Theorems.hex_d1.hex_24.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05998
import Theorems.hex_aa.hex_31.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05999
import Theorems.hex_c7.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06000

theorem solution (n : Nat)
    (hn : 45647159062049219 < n) (hupper : n <= 52577951070072157) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_48990174618878459 : n ≤ 48990174618878459 then
    if h_47222349787253777 : n ≤ 47222349787253777 then
      if h_46428053317184683 : n ≤ 46428053317184683 then
        if h_46035954849072271 : n ≤ 46035954849072271 then
          if h_45776383750572359 : n ≤ 45776383750572359 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05951 n (by omega) (by omega)
          else
            if h_45905987804844491 : n ≤ 45905987804844491 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05952 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05953 n (by omega) (by omega)
        else
          if h_46166267600448683 : n ≤ 46166267600448683 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05954 n (by omega) (by omega)
          else
            if h_46296976726111091 : n ≤ 46296976726111091 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05955 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05956 n (by omega) (by omega)
      else
        if h_46823519194527539 : n ≤ 46823519194527539 then
          if h_46559504231049353 : n ≤ 46559504231049353 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05957 n (by omega) (by omega)
          else
            if h_46691324199942181 : n ≤ 46691324199942181 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05958 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05959 n (by omega) (by omega)
        else
          if h_46956087854639903 : n ≤ 46956087854639903 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05960 n (by omega) (by omega)
          else
            if h_47089030975783183 : n ≤ 47089030975783183 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05961 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05962 n (by omega) (by omega)
    else
      if h_48030184309685159 : n ≤ 48030184309685159 then
        if h_47624543364762569 : n ≤ 47624543364762569 then
          if h_47356043327294809 : n ≤ 47356043327294809 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05963 n (by omega) (by omega)
          else
            if h_47490107147715917 : n ≤ 47490107147715917 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05964 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05965 n (by omega) (by omega)
        else
          if h_47759371087108327 : n ≤ 47759371087108327 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05966 n (by omega) (by omega)
          else
            if h_47894587235230157 : n ≤ 47894587235230157 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05967 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05968 n (by omega) (by omega)
      else
        if h_48439292053216609 : n ≤ 48439292053216609 then
          if h_48166165750983607 : n ≤ 48166165750983607 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05969 n (by omega) (by omega)
          else
            if h_48302537215437041 : n ≤ 48302537215437041 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05970 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05971 n (by omega) (by omega)
        else
          if h_48713966995850459 : n ≤ 48713966995850459 then
            if h_48576436810595501 : n ≤ 48576436810595501 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05972 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05973 n (by omega) (by omega)
          else
            if h_48851888341873579 : n ≤ 48851888341873579 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05974 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05975 n (by omega) (by omega)
  else
    if h_50680689030056167 : n ≤ 50680689030056167 then
      if h_49828282537902301 : n ≤ 49828282537902301 then
        if h_49407465570805301 : n ≤ 49407465570805301 then
          if h_49128875788624781 : n ≤ 49128875788624781 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05976 n (by omega) (by omega)
          else
            if h_49267974124117741 : n ≤ 49267974124117741 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05977 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05978 n (by omega) (by omega)
        else
          if h_49547349690578717 : n ≤ 49547349690578717 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05979 n (by omega) (by omega)
          else
            if h_49687613854043441 : n ≤ 49687613854043441 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05980 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05981 n (by omega) (by omega)
      else
        if h_50252659860809981 : n ≤ 50252659860809981 then
          if h_49969351251746347 : n ≤ 49969351251746347 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05982 n (by omega) (by omega)
          else
            if h_50110822626898829 : n ≤ 50110822626898829 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05983 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05984 n (by omega) (by omega)
        else
          if h_50394924297009931 : n ≤ 50394924297009931 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05985 n (by omega) (by omega)
          else
            if h_50537601585282509 : n ≤ 50537601585282509 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05986 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05987 n (by omega) (by omega)
    else
      if h_51547710187723391 : n ≤ 51547710187723391 then
        if h_51112347379822541 : n ≤ 51112347379822541 then
          if h_50824160876346113 : n ≤ 50824160876346113 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05988 n (by omega) (by omega)
          else
            if h_50968049562026897 : n ≤ 50968049562026897 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05989 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05990 n (by omega) (by omega)
        else
          if h_51257061522238177 : n ≤ 51257061522238177 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05991 n (by omega) (by omega)
          else
            if h_51402182026563013 : n ≤ 51402182026563013 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05992 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05993 n (by omega) (by omega)
      else
        if h_51986731472004001 : n ≤ 51986731472004001 then
          if h_51693643237939799 : n ≤ 51693643237939799 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05994 n (by omega) (by omega)
          else
            if h_51839976535395683 : n ≤ 51839976535395683 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05995 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05996 n (by omega) (by omega)
        else
          if h_52281523516584163 : n ≤ 52281523516584163 then
            if h_52133917137639367 : n ≤ 52133917137639367 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05997 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05998 n (by omega) (by omega)
          else
            if h_52429527668252957 : n ≤ 52429527668252957 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05999 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06000 n (by omega) (by omega)
