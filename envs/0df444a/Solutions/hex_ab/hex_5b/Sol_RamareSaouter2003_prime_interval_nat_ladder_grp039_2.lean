-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp039
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:24.037633+00:00
-- url     : https://prove2.me/submissions/b6fbedcb-5be9-4417-9351-815d33d53e0a

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_d7.hex_ad.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01901
import Theorems.hex_a2.hex_93.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01902
import Theorems.hex_5c.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01903
import Theorems.hex_35.hex_0b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01904
import Theorems.hex_ee.hex_c8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01905
import Theorems.hex_1b.hex_53.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01906
import Theorems.hex_d8.hex_35.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01907
import Theorems.hex_01.hex_8b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01908
import Theorems.hex_57.hex_7e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01909
import Theorems.hex_ec.hex_83.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01910
import Theorems.hex_e9.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01911
import Theorems.hex_bf.hex_ab.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01912
import Theorems.hex_44.hex_e9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01913
import Theorems.hex_27.hex_d1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01914
import Theorems.hex_21.hex_34.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01915
import Theorems.hex_6a.hex_99.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01916
import Theorems.hex_78.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01917
import Theorems.hex_f5.hex_4e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01918
import Theorems.hex_58.hex_1d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01919
import Theorems.hex_19.hex_85.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01920
import Theorems.hex_70.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01921
import Theorems.hex_97.hex_b9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01922
import Theorems.hex_52.hex_d3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01923
import Theorems.hex_0c.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01924
import Theorems.hex_da.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01925
import Theorems.hex_ac.hex_e1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01926
import Theorems.hex_e2.hex_9f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01927
import Theorems.hex_d9.hex_76.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01928
import Theorems.hex_18.hex_a2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01929
import Theorems.hex_e3.hex_8a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01930
import Theorems.hex_e3.hex_e8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01931
import Theorems.hex_0f.hex_0b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01932
import Theorems.hex_6b.hex_f9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01933
import Theorems.hex_0b.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01934
import Theorems.hex_b8.hex_db.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01935
import Theorems.hex_8f.hex_6e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01936
import Theorems.hex_6b.hex_0c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01937
import Theorems.hex_9e.hex_a5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01938
import Theorems.hex_eb.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01939
import Theorems.hex_5b.hex_de.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01940
import Theorems.hex_55.hex_24.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01941
import Theorems.hex_2c.hex_9f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01942
import Theorems.hex_e1.hex_cd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01943
import Theorems.hex_1d.hex_c7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01944
import Theorems.hex_38.hex_31.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01945
import Theorems.hex_9e.hex_4b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01946
import Theorems.hex_a4.hex_45.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01947
import Theorems.hex_23.hex_34.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01948
import Theorems.hex_63.hex_d2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01949
import Theorems.hex_49.hex_a1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01950

theorem solution (n : Nat)
    (hn : 973153707433 < n) (hupper : n <= 1104932290381) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_1036960086947 : n ≤ 1036960086947 then
    if h_1003274982103 : n ≤ 1003274982103 then
      if h_988098536569 : n ≤ 988098536569 then
        if h_980597390797 : n ≤ 980597390797 then
          if h_975628578019 : n ≤ 975628578019 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01901 n (by omega) (by omega)
          else
            if h_978109800347 : n ≤ 978109800347 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01902 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01903 n (by omega) (by omega)
        else
          if h_983091366013 : n ≤ 983091366013 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01904 n (by omega) (by omega)
          else
            if h_985591742389 : n ≤ 985591742389 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01905 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01906 n (by omega) (by omega)
      else
        if h_995657592299 : n ≤ 995657592299 then
          if h_990611765021 : n ≤ 990611765021 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01907 n (by omega) (by omega)
          else
            if h_993131444771 : n ≤ 993131444771 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01908 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01909 n (by omega) (by omega)
        else
          if h_998190224281 : n ≤ 998190224281 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01910 n (by omega) (by omega)
          else
            if h_1000729357627 : n ≤ 1000729357627 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01911 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01912 n (by omega) (by omega)
    else
      if h_1018684539317 : n ≤ 1018684539317 then
        if h_1010950560911 : n ≤ 1010950560911 then
          if h_1005827046677 : n ≤ 1005827046677 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01913 n (by omega) (by omega)
          else
            if h_1008385567529 : n ≤ 1008385567529 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01914 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01915 n (by omega) (by omega)
        else
          if h_1013522043137 : n ≤ 1013522043137 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01916 n (by omega) (by omega)
          else
            if h_1016100030443 : n ≤ 1016100030443 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01917 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01918 n (by omega) (by omega)
      else
        if h_1026477359009 : n ≤ 1026477359009 then
          if h_1021275586063 : n ≤ 1021275586063 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01919 n (by omega) (by omega)
          else
            if h_1023873187111 : n ≤ 1023873187111 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01920 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01921 n (by omega) (by omega)
        else
          if h_1031705481853 : n ≤ 1031705481853 then
            if h_1029088118459 : n ≤ 1029088118459 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01922 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01923 n (by omega) (by omega)
          else
            if h_1034329465781 : n ≤ 1034329465781 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01924 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01925 n (by omega) (by omega)
  else
    if h_1069051363603 : n ≤ 1069051363603 then
      if h_1052884133363 : n ≤ 1052884133363 then
        if h_1044891940997 : n ≤ 1044891940997 then
          if h_1039597362049 : n ≤ 1039597362049 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01926 n (by omega) (by omega)
          else
            if h_1042241307781 : n ≤ 1042241307781 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01927 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01928 n (by omega) (by omega)
        else
          if h_1047549278341 : n ≤ 1047549278341 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01929 n (by omega) (by omega)
          else
            if h_1050213336847 : n ≤ 1050213336847 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01930 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01931 n (by omega) (by omega)
      else
        if h_1060937121089 : n ≤ 1060937121089 then
          if h_1055561684963 : n ≤ 1055561684963 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01932 n (by omega) (by omega)
          else
            if h_1058246008531 : n ≤ 1058246008531 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01933 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01934 n (by omega) (by omega)
        else
          if h_1063635039647 : n ≤ 1063635039647 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01935 n (by omega) (by omega)
          else
            if h_1066339781411 : n ≤ 1066339781411 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01936 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01937 n (by omega) (by omega)
    else
      if h_1085465470259 : n ≤ 1085465470259 then
        if h_1077227324347 : n ≤ 1077227324347 then
          if h_1071769803319 : n ≤ 1071769803319 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01938 n (by omega) (by omega)
          else
            if h_1074495117841 : n ≤ 1074495117841 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01939 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01940 n (by omega) (by omega)
        else
          if h_1079966440369 : n ≤ 1079966440369 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01941 n (by omega) (by omega)
          else
            if h_1082712483169 : n ≤ 1082712483169 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01942 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01943 n (by omega) (by omega)
      else
        if h_1093766271583 : n ≤ 1093766271583 then
          if h_1088225418961 : n ≤ 1088225418961 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01944 n (by omega) (by omega)
          else
            if h_1090992346879 : n ≤ 1090992346879 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01945 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01946 n (by omega) (by omega)
        else
          if h_1099335181709 : n ≤ 1099335181709 then
            if h_1096547210651 : n ≤ 1096547210651 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01947 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01948 n (by omega) (by omega)
          else
            if h_1102130202317 : n ≤ 1102130202317 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01949 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01950 n (by omega) (by omega)
