-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp040
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:24.05921+00:00
-- url     : https://prove2.me/submissions/862c7f86-a579-47ea-a93f-87968eda7077

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_2c.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01951
import Theorems.hex_d4.hex_72.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01952
import Theorems.hex_06.hex_6e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01953
import Theorems.hex_00.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01954
import Theorems.hex_5d.hex_a4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01955
import Theorems.hex_b0.hex_53.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01956
import Theorems.hex_04.hex_69.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01957
import Theorems.hex_64.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01958
import Theorems.hex_7b.hex_59.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01959
import Theorems.hex_aa.hex_9f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01960
import Theorems.hex_e3.hex_16.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01961
import Theorems.hex_8a.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01962
import Theorems.hex_0a.hex_4b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01963
import Theorems.hex_9e.hex_74.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01964
import Theorems.hex_88.hex_8c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01965
import Theorems.hex_2d.hex_c6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01966
import Theorems.hex_95.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01967
import Theorems.hex_74.hex_0a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01968
import Theorems.hex_42.hex_70.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01969
import Theorems.hex_db.hex_43.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01970
import Theorems.hex_a7.hex_95.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01971
import Theorems.hex_80.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01972
import Theorems.hex_0e.hex_0c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01973
import Theorems.hex_6d.hex_6f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01974
import Theorems.hex_85.hex_92.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01975
import Theorems.hex_ad.hex_1b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01976
import Theorems.hex_54.hex_31.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01977
import Theorems.hex_65.hex_9e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01978
import Theorems.hex_e3.hex_b9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01979
import Theorems.hex_d9.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01980
import Theorems.hex_d8.hex_46.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01981
import Theorems.hex_e1.hex_62.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01982
import Theorems.hex_e3.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01983
import Theorems.hex_d7.hex_b5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01984
import Theorems.hex_30.hex_86.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01985
import Theorems.hex_4b.hex_53.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01986
import Theorems.hex_fc.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01987
import Theorems.hex_2a.hex_51.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01988
import Theorems.hex_b7.hex_87.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01989
import Theorems.hex_ce.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01990
import Theorems.hex_f0.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01991
import Theorems.hex_e6.hex_21.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01992
import Theorems.hex_1d.hex_4f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01993
import Theorems.hex_38.hex_e3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01994
import Theorems.hex_96.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01995
import Theorems.hex_91.hex_d0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01996
import Theorems.hex_bc.hex_68.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01997
import Theorems.hex_b7.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01998
import Theorems.hex_af.hex_ac.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01999
import Theorems.hex_c1.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02000

theorem solution (n : Nat)
    (hn : 1104932290381 < n) (hupper : n <= 1254452690677) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_1177334164483 : n ≤ 1177334164483 then
    if h_1139115117031 : n ≤ 1139115117031 then
      if h_1121894232157 : n ≤ 1121894232157 then
        if h_1113381136817 : n ≤ 1113381136817 then
          if h_1107741463579 : n ≤ 1107741463579 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01951 n (by omega) (by omega)
          else
            if h_1110557739787 : n ≤ 1110557739787 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01952 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01953 n (by omega) (by omega)
        else
          if h_1116211672447 : n ≤ 1116211672447 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01954 n (by omega) (by omega)
          else
            if h_1119049364959 : n ≤ 1119049364959 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01955 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01956 n (by omega) (by omega)
      else
        if h_1130472062393 : n ≤ 1130472062393 then
          if h_1124746292027 : n ≤ 1124746292027 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01957 n (by omega) (by omega)
          else
            if h_1127605562771 : n ≤ 1127605562771 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01958 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01959 n (by omega) (by omega)
        else
          if h_1133345809153 : n ≤ 1133345809153 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01960 n (by omega) (by omega)
          else
            if h_1136226821287 : n ≤ 1136226821287 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01961 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01962 n (by omega) (by omega)
    else
      if h_1156598875903 : n ≤ 1156598875903 then
        if h_1147823889281 : n ≤ 1147823889281 then
          if h_1142010714697 : n ≤ 1142010714697 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01963 n (by omega) (by omega)
          else
            if h_1144913632649 : n ≤ 1144913632649 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01964 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01965 n (by omega) (by omega)
        else
          if h_1150741502987 : n ≤ 1150741502987 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01966 n (by omega) (by omega)
          else
            if h_1153666492369 : n ≤ 1153666492369 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01967 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01968 n (by omega) (by omega)
      else
        if h_1165440577549 : n ≤ 1165440577549 then
          if h_1159538672143 : n ≤ 1159538672143 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01969 n (by omega) (by omega)
          else
            if h_1162485899851 : n ≤ 1162485899851 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01970 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01971 n (by omega) (by omega)
        else
          if h_1171372358129 : n ≤ 1171372358129 then
            if h_1168402723993 : n ≤ 1168402723993 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01972 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01973 n (by omega) (by omega)
          else
            if h_1174349498681 : n ≤ 1174349498681 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01974 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01975 n (by omega) (by omega)
  else
    if h_1213744057891 : n ≤ 1213744057891 then
      if h_1195401252319 : n ≤ 1195401252319 then
        if h_1186333502899 : n ≤ 1186333502899 then
          if h_1180326374449 : n ≤ 1180326374449 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01976 n (by omega) (by omega)
          else
            if h_1183326147613 : n ≤ 1183326147613 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01977 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01978 n (by omega) (by omega)
        else
          if h_1189348459319 : n ≤ 1189348459319 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01979 n (by omega) (by omega)
          else
            if h_1192371036037 : n ≤ 1192371036037 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01980 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01981 n (by omega) (by omega)
      else
        if h_1204537930417 : n ≤ 1204537930417 then
          if h_1198439127341 : n ≤ 1198439127341 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01982 n (by omega) (by omega)
          else
            if h_1201484680247 : n ≤ 1201484680247 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01983 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01984 n (by omega) (by omega)
        else
          if h_1207598897159 : n ≤ 1207598897159 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01985 n (by omega) (by omega)
          else
            if h_1210667599879 : n ≤ 1210667599879 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01986 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01987 n (by omega) (by omega)
    else
      if h_1232366764963 : n ≤ 1232366764963 then
        if h_1223020159663 : n ≤ 1223020159663 then
          if h_1216828290863 : n ≤ 1216828290863 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01988 n (by omega) (by omega)
          else
            if h_1219920318271 : n ≤ 1219920318271 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01989 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01990 n (by omega) (by omega)
        else
          if h_1226127834839 : n ≤ 1226127834839 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01991 n (by omega) (by omega)
          else
            if h_1229243363353 : n ≤ 1229243363353 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01992 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01993 n (by omega) (by omega)
      else
        if h_1241784406459 : n ≤ 1241784406459 then
          if h_1235498059417 : n ≤ 1235498059417 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01994 n (by omega) (by omega)
          else
            if h_1238637266641 : n ≤ 1238637266641 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01995 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01996 n (by omega) (by omega)
        else
          if h_1248102563287 : n ≤ 1248102563287 then
            if h_1244939498731 : n ≤ 1244939498731 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01997 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01998 n (by omega) (by omega)
          else
            if h_1251273620647 : n ≤ 1251273620647 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01999 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02000 n (by omega) (by omega)
