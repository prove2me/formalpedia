-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp019
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:46.063851+00:00
-- url     : https://prove2.me/submissions/9aa0708d-36ba-4ee8-a654-69dcc9e01648

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_5c.hex_c6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00901
import Theorems.hex_33.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00902
import Theorems.hex_e2.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00903
import Theorems.hex_0d.hex_8b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00904
import Theorems.hex_e2.hex_01.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00905
import Theorems.hex_8b.hex_43.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00906
import Theorems.hex_44.hex_98.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00907
import Theorems.hex_36.hex_83.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00908
import Theorems.hex_c9.hex_f8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00909
import Theorems.hex_7f.hex_92.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00910
import Theorems.hex_4a.hex_59.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00911
import Theorems.hex_4f.hex_93.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00912
import Theorems.hex_35.hex_28.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00913
import Theorems.hex_56.hex_fe.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00914
import Theorems.hex_bc.hex_4a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00915
import Theorems.hex_2d.hex_8c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00916
import Theorems.hex_4e.hex_0c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00917
import Theorems.hex_1a.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00918
import Theorems.hex_51.hex_11.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00919
import Theorems.hex_14.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00920
import Theorems.hex_b1.hex_de.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00921
import Theorems.hex_e1.hex_06.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00922
import Theorems.hex_4a.hex_f0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00923
import Theorems.hex_26.hex_51.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00924
import Theorems.hex_0a.hex_c8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00925
import Theorems.hex_d8.hex_a8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00926
import Theorems.hex_ef.hex_97.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00927
import Theorems.hex_a5.hex_cc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00928
import Theorems.hex_d2.hex_a3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00929
import Theorems.hex_af.hex_fc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00930
import Theorems.hex_c1.hex_cd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00931
import Theorems.hex_e2.hex_68.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00932
import Theorems.hex_b7.hex_9d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00933
import Theorems.hex_6c.hex_3b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00934
import Theorems.hex_24.hex_6f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00935
import Theorems.hex_dc.hex_0c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00936
import Theorems.hex_d4.hex_c3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00937
import Theorems.hex_ff.hex_f3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00938
import Theorems.hex_7b.hex_86.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00939
import Theorems.hex_60.hex_ab.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00940
import Theorems.hex_2b.hex_0d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00941
import Theorems.hex_d0.hex_2b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00942
import Theorems.hex_90.hex_8b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00943
import Theorems.hex_a5.hex_35.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00944
import Theorems.hex_17.hex_74.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00945
import Theorems.hex_f4.hex_8e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00946
import Theorems.hex_7a.hex_df.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00947
import Theorems.hex_90.hex_d6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00948
import Theorems.hex_68.hex_9f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00949
import Theorems.hex_0f.hex_d3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00950

theorem solution (n : Nat)
    (hn : 80362118567 < n) (hupper : n <= 90188138827) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_85130317549 : n ≤ 85130317549 then
    if h_82615803157 : n ≤ 82615803157 then
      if h_81480995147 : n ≤ 81480995147 then
        if h_80919579821 : n ≤ 80919579821 then
          if h_80547501373 : n ≤ 80547501373 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00901 n (by omega) (by omega)
          else
            if h_80733321443 : n ≤ 80733321443 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00902 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00903 n (by omega) (by omega)
        else
          if h_81106277563 : n ≤ 81106277563 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00904 n (by omega) (by omega)
          else
            if h_81293415589 : n ≤ 81293415589 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00905 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00906 n (by omega) (by omega)
      else
        if h_82046393137 : n ≤ 82046393137 then
          if h_81669017281 : n ≤ 81669017281 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00907 n (by omega) (by omega)
          else
            if h_81857482943 : n ≤ 81857482943 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00908 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00909 n (by omega) (by omega)
        else
          if h_82235749307 : n ≤ 82235749307 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00910 n (by omega) (by omega)
          else
            if h_82425552271 : n ≤ 82425552271 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00911 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00912 n (by omega) (by omega)
    else
      if h_83766774677 : n ≤ 83766774677 then
        if h_83189253871 : n ≤ 83189253871 then
          if h_82806503011 : n ≤ 82806503011 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00913 n (by omega) (by omega)
          else
            if h_82997652911 : n ≤ 82997652911 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00914 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00915 n (by omega) (by omega)
        else
          if h_83381307103 : n ≤ 83381307103 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00916 n (by omega) (by omega)
          else
            if h_83573813707 : n ≤ 83573813707 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00917 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00918 n (by omega) (by omega)
      else
        if h_84348395099 : n ≤ 84348395099 then
          if h_83960191171 : n ≤ 83960191171 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00919 n (by omega) (by omega)
          else
            if h_84154064299 : n ≤ 84154064299 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00920 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00921 n (by omega) (by omega)
        else
          if h_84738434281 : n ≤ 84738434281 then
            if h_84543184723 : n ≤ 84543184723 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00922 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00923 n (by omega) (by omega)
          else
            if h_84934144837 : n ≤ 84934144837 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00924 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00925 n (by omega) (by omega)
  else
    if h_87520845109 : n ≤ 87520845109 then
      if h_86317121197 : n ≤ 86317121197 then
        if h_85721619637 : n ≤ 85721619637 then
          if h_85326953477 : n ≤ 85326953477 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00926 n (by omega) (by omega)
          else
            if h_85524053801 : n ≤ 85524053801 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00927 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00928 n (by omega) (by omega)
        else
          if h_85919652019 : n ≤ 85919652019 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00929 n (by omega) (by omega)
          else
            if h_86118152149 : n ≤ 86118152149 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00930 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00931 n (by omega) (by omega)
      else
        if h_86916852791 : n ≤ 86916852791 then
          if h_86516560213 : n ≤ 86516560213 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00932 n (by omega) (by omega)
          else
            if h_86716470397 : n ≤ 86716470397 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00933 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00934 n (by omega) (by omega)
        else
          if h_87117708619 : n ≤ 87117708619 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00935 n (by omega) (by omega)
          else
            if h_87319039007 : n ≤ 87319039007 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00936 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00937 n (by omega) (by omega)
    else
      if h_88741735783 : n ≤ 88741735783 then
        if h_88129129079 : n ≤ 88129129079 then
          if h_87723128047 : n ≤ 87723128047 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00938 n (by omega) (by omega)
          else
            if h_87925888987 : n ≤ 87925888987 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00939 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00940 n (by omega) (by omega)
        else
          if h_88332849469 : n ≤ 88332849469 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00941 n (by omega) (by omega)
          else
            if h_88537051327 : n ≤ 88537051327 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00942 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00943 n (by omega) (by omega)
      else
        if h_89358696613 : n ≤ 89358696613 then
          if h_88946904049 : n ≤ 88946904049 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00944 n (by omega) (by omega)
          else
            if h_89152557253 : n ≤ 89152557253 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00945 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00946 n (by omega) (by omega)
        else
          if h_89772438361 : n ≤ 89772438361 then
            if h_89565323219 : n ≤ 89565323219 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00947 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00948 n (by omega) (by omega)
          else
            if h_89980043171 : n ≤ 89980043171 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00949 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00950 n (by omega) (by omega)
