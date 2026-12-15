-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp041
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:24.189782+00:00
-- url     : https://prove2.me/submissions/d6cba91a-75fe-4d54-a09b-9dcb76cbdbfa

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_0b.hex_27.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02001
import Theorems.hex_c0.hex_12.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02002
import Theorems.hex_17.hex_4f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02003
import Theorems.hex_89.hex_55.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02004
import Theorems.hex_e6.hex_cf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02005
import Theorems.hex_8d.hex_8d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02006
import Theorems.hex_7c.hex_c6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02007
import Theorems.hex_c9.hex_8c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02008
import Theorems.hex_00.hex_6b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02009
import Theorems.hex_76.hex_11.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02010
import Theorems.hex_94.hex_88.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02011
import Theorems.hex_fe.hex_2d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02012
import Theorems.hex_b1.hex_4c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02013
import Theorems.hex_8a.hex_e3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02014
import Theorems.hex_62.hex_87.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02015
import Theorems.hex_90.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02016
import Theorems.hex_45.hex_58.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02017
import Theorems.hex_dd.hex_9e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02018
import Theorems.hex_fa.hex_13.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02019
import Theorems.hex_4e.hex_03.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02020
import Theorems.hex_6f.hex_1b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02021
import Theorems.hex_e6.hex_8b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02022
import Theorems.hex_d4.hex_37.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02023
import Theorems.hex_55.hex_3e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02024
import Theorems.hex_c4.hex_63.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02025
import Theorems.hex_a7.hex_65.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02026
import Theorems.hex_c0.hex_93.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02027
import Theorems.hex_98.hex_a0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02028
import Theorems.hex_42.hex_11.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02029
import Theorems.hex_9a.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02030
import Theorems.hex_2a.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02031
import Theorems.hex_23.hex_1c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02032
import Theorems.hex_cb.hex_b7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02033
import Theorems.hex_52.hex_48.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02034
import Theorems.hex_ad.hex_61.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02035
import Theorems.hex_b2.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02036
import Theorems.hex_13.hex_cd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02037
import Theorems.hex_38.hex_08.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02038
import Theorems.hex_4b.hex_0e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02039
import Theorems.hex_e5.hex_11.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02040
import Theorems.hex_28.hex_a8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02041
import Theorems.hex_23.hex_4d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02042
import Theorems.hex_2e.hex_a8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02043
import Theorems.hex_d5.hex_55.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02044
import Theorems.hex_95.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02045
import Theorems.hex_6b.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02046
import Theorems.hex_dd.hex_96.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02047
import Theorems.hex_87.hex_c3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02048
import Theorems.hex_d7.hex_22.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02049
import Theorems.hex_70.hex_fc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02050

theorem solution (n : Nat)
    (hn : 1254452690677 < n) (hupper : n <= 1424081223991) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_1336593334243 : n ≤ 1336593334243 then
    if h_1293233896243 : n ≤ 1293233896243 then
      if h_1273696507283 : n ≤ 1273696507283 then
        if h_1264038178217 : n ≤ 1264038178217 then
          if h_1257639793489 : n ≤ 1257639793489 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02001 n (by omega) (by omega)
          else
            if h_1260834949267 : n ≤ 1260834949267 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02002 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02003 n (by omega) (by omega)
        else
          if h_1267249500551 : n ≤ 1267249500551 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02004 n (by omega) (by omega)
          else
            if h_1270468936819 : n ≤ 1270468936819 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02005 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02006 n (by omega) (by omega)
      else
        if h_1283428228441 : n ≤ 1283428228441 then
          if h_1276932232391 : n ≤ 1276932232391 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02007 n (by omega) (by omega)
          else
            if h_1280176132607 : n ≤ 1280176132607 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02008 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02009 n (by omega) (by omega)
        else
          if h_1286688540551 : n ≤ 1286688540551 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02010 n (by omega) (by omega)
          else
            if h_1289957089601 : n ≤ 1289957089601 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02011 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02012 n (by omega) (by omega)
    else
      if h_1313069310923 : n ≤ 1313069310923 then
        if h_1303114069391 : n ≤ 1303114069391 then
          if h_1296518981227 : n ≤ 1296518981227 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02013 n (by omega) (by omega)
          else
            if h_1299812365331 : n ≤ 1299812365331 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02014 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02015 n (by omega) (by omega)
        else
          if h_1306424114399 : n ≤ 1306424114399 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02016 n (by omega) (by omega)
          else
            if h_1309742521211 : n ≤ 1309742521211 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02017 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02018 n (by omega) (by omega)
      else
        if h_1323100187891 : n ≤ 1323100187891 then
          if h_1316404504501 : n ≤ 1316404504501 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02019 n (by omega) (by omega)
          else
            if h_1319748123139 : n ≤ 1319748123139 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02020 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02021 n (by omega) (by omega)
        else
          if h_1329829741013 : n ≤ 1329829741013 then
            if h_1326460720153 : n ≤ 1326460720153 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02022 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02023 n (by omega) (by omega)
          else
            if h_1333207271947 : n ≤ 1333207271947 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02024 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02025 n (by omega) (by omega)
  else
    if h_1377899383801 : n ≤ 1377899383801 then
      if h_1357090070719 : n ≤ 1357090070719 then
        if h_1346802924007 : n ≤ 1346802924007 then
          if h_1339987949371 : n ≤ 1339987949371 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02026 n (by omega) (by omega)
          else
            if h_1343391138757 : n ≤ 1343391138757 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02027 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02028 n (by omega) (by omega)
        else
          if h_1350223326649 : n ≤ 1350223326649 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02029 n (by omega) (by omega)
          else
            if h_1353652368247 : n ≤ 1353652368247 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02030 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02031 n (by omega) (by omega)
      else
        if h_1367455360627 : n ≤ 1367455360627 then
          if h_1360536455731 : n ≤ 1360536455731 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02032 n (by omega) (by omega)
          else
            if h_1363991545109 : n ≤ 1363991545109 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02033 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02034 n (by omega) (by omega)
        else
          if h_1370927924227 : n ≤ 1370927924227 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02035 n (by omega) (by omega)
          else
            if h_1374409257937 : n ≤ 1374409257937 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02036 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02037 n (by omega) (by omega)
    else
      if h_1399026013393 : n ≤ 1399026013393 then
        if h_1388422734943 : n ≤ 1388422734943 then
          if h_1381398323741 : n ≤ 1381398323741 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02038 n (by omega) (by omega)
          else
            if h_1384906100111 : n ≤ 1384906100111 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02039 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02040 n (by omega) (by omega)
        else
          if h_1391948250587 : n ≤ 1391948250587 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02041 n (by omega) (by omega)
          else
            if h_1395482669311 : n ≤ 1395482669311 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02042 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02043 n (by omega) (by omega)
      else
        if h_1409709822761 : n ≤ 1409709822761 then
          if h_1402578305347 : n ≤ 1402578305347 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02044 n (by omega) (by omega)
          else
            if h_1406139567631 : n ≤ 1406139567631 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02045 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02046 n (by omega) (by omega)
        else
          if h_1416877401791 : n ≤ 1416877401791 then
            if h_1413289093313 : n ≤ 1413289093313 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02047 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02048 n (by omega) (by omega)
          else
            if h_1420474771117 : n ≤ 1420474771117 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02049 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02050 n (by omega) (by omega)
