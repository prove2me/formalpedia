-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp142
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:20.031071+00:00
-- url     : https://prove2.me/submissions/3285e91c-34c7-4563-b8ad-e9c77df78b90

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_ce.hex_85.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07051
import Theorems.hex_76.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07052
import Theorems.hex_b5.hex_24.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07053
import Theorems.hex_dd.hex_0b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07054
import Theorems.hex_0e.hex_0d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07055
import Theorems.hex_d3.hex_fd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07056
import Theorems.hex_37.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07057
import Theorems.hex_31.hex_b5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07058
import Theorems.hex_9d.hex_92.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07059
import Theorems.hex_fc.hex_03.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07060
import Theorems.hex_4f.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07061
import Theorems.hex_9e.hex_83.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07062
import Theorems.hex_86.hex_80.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07063
import Theorems.hex_46.hex_a7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07064
import Theorems.hex_59.hex_74.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07065
import Theorems.hex_a9.hex_fe.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07066
import Theorems.hex_65.hex_7c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07067
import Theorems.hex_c0.hex_af.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07068
import Theorems.hex_6b.hex_34.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07069
import Theorems.hex_77.hex_df.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07070
import Theorems.hex_40.hex_3e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07071
import Theorems.hex_7e.hex_77.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07072
import Theorems.hex_c8.hex_64.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07073
import Theorems.hex_90.hex_1c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07074
import Theorems.hex_c9.hex_42.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07075
import Theorems.hex_3b.hex_41.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07076
import Theorems.hex_27.hex_3d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07077
import Theorems.hex_d1.hex_cf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07078
import Theorems.hex_64.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07079
import Theorems.hex_9e.hex_28.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07080
import Theorems.hex_97.hex_88.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07081
import Theorems.hex_3d.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07082
import Theorems.hex_88.hex_27.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07083
import Theorems.hex_74.hex_13.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07084
import Theorems.hex_f6.hex_ea.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07085
import Theorems.hex_59.hex_51.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07086
import Theorems.hex_32.hex_06.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07087
import Theorems.hex_69.hex_5b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07088
import Theorems.hex_e1.hex_a7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07089
import Theorems.hex_74.hex_92.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07090
import Theorems.hex_6a.hex_19.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07091
import Theorems.hex_7f.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07092
import Theorems.hex_bd.hex_a4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07093
import Theorems.hex_d0.hex_87.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07094
import Theorems.hex_51.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07095
import Theorems.hex_6e.hex_d6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07096
import Theorems.hex_8e.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07097
import Theorems.hex_83.hex_fe.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07098
import Theorems.hex_72.hex_25.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07099
import Theorems.hex_e8.hex_ec.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07100

theorem solution (n : Nat)
    (hn : 1023391151980165547 < n) (hupper : n <= 1178786480577465181) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_1098344295172336391 : n ≤ 1098344295172336391 then
    if h_1058707905085886689 : n ≤ 1058707905085886689 then
      if h_1040899694905188043 : n ≤ 1040899694905188043 then
        if h_1032108261835286683 : n ≤ 1032108261835286683 then
          if h_1026288656992815269 : n ≤ 1026288656992815269 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07051 n (by omega) (by omega)
          else
            if h_1029194356498060591 : n ≤ 1029194356498060591 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07052 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07053 n (by omega) (by omega)
        else
          if h_1035030473866393547 : n ≤ 1035030473866393547 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07054 n (by omega) (by omega)
          else
            if h_1037960943006279209 : n ≤ 1037960943006279209 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07055 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07056 n (by omega) (by omega)
      else
        if h_1049766042223203343 : n ≤ 1049766042223203343 then
          if h_1043846773736847569 : n ≤ 1043846773736847569 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07057 n (by omega) (by omega)
          else
            if h_1046802223719459979 : n ≤ 1046802223719459979 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07058 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07059 n (by omega) (by omega)
        else
          if h_1052738234695091951 : n ≤ 1052738234695091951 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07060 n (by omega) (by omega)
          else
            if h_1055718853708261121 : n ≤ 1055718853708261121 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07061 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07062 n (by omega) (by omega)
    else
      if h_1076820795836329913 : n ≤ 1076820795836329913 then
        if h_1067725932197611669 : n ≤ 1067725932197611669 then
          if h_1061705424991458437 : n ≤ 1061705424991458437 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07063 n (by omega) (by omega)
          else
            if h_1064711408750593861 : n ≤ 1064711408750593861 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07064 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07065 n (by omega) (by omega)
        else
          if h_1070748988653334723 : n ≤ 1070748988653334723 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07066 n (by omega) (by omega)
          else
            if h_1073780606502889927 : n ≤ 1073780606502889927 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07067 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07068 n (by omega) (by omega)
      else
        if h_1085993069421192007 : n ≤ 1085993069421192007 then
          if h_1079869599600995743 : n ≤ 1079869599600995743 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07069 n (by omega) (by omega)
          else
            if h_1082927013172832507 : n ≤ 1082927013172832507 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07070 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07071 n (by omega) (by omega)
        else
          if h_1092151277235397751 : n ≤ 1092151277235397751 then
            if h_1089067847141481619 : n ≤ 1089067847141481619 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07072 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07073 n (by omega) (by omega)
          else
            if h_1095243327559280437 : n ≤ 1095243327559280437 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07074 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07075 n (by omega) (by omega)
  else
    if h_1136247279940535557 : n ≤ 1136247279940535557 then
      if h_1117135093169633003 : n ≤ 1117135093169633003 then
        if h_1107699748389186919 : n ≤ 1107699748389186919 then
          if h_1101453869499602639 : n ≤ 1101453869499602639 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07076 n (by omega) (by omega)
          else
            if h_1104572419818534911 : n ≤ 1104572419818534911 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07077 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07078 n (by omega) (by omega)
        else
          if h_1110835975087275887 : n ≤ 1110835975087275887 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07079 n (by omega) (by omega)
          else
            if h_1113981087334355441 : n ≤ 1113981087334355441 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07080 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07081 n (by omega) (by omega)
      else
        if h_1126650665874249221 : n ≤ 1126650665874249221 then
          if h_1120298036996312393 : n ≤ 1120298036996312393 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07082 n (by omega) (by omega)
          else
            if h_1123469793493410887 : n ≤ 1123469793493410887 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07083 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07084 n (by omega) (by omega)
        else
          if h_1129840414068831833 : n ≤ 1129840414068831833 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07085 n (by omega) (by omega)
          else
            if h_1133039303817970357 : n ≤ 1133039303817970357 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07086 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07087 n (by omega) (by omega)
    else
      if h_1155686609580275939 : n ≤ 1155686609580275939 then
        if h_1145925721471675439 : n ≤ 1145925721471675439 then
          if h_1139464321290118919 : n ≤ 1139464321290118919 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07088 n (by omega) (by omega)
          else
            if h_1142690472720930739 : n ≤ 1142690472720930739 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07089 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07090 n (by omega) (by omega)
        else
          if h_1149170166071243581 : n ≤ 1149170166071243581 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07091 n (by omega) (by omega)
          else
            if h_1152423819804356081 : n ≤ 1152423819804356081 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07092 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07093 n (by omega) (by omega)
      else
        if h_1165530489251140093 : n ≤ 1165530489251140093 then
          if h_1158958481466096149 : n ≤ 1158958481466096149 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07094 n (by omega) (by omega)
          else
            if h_1162239838459899973 : n ≤ 1162239838459899973 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07095 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07096 n (by omega) (by omega)
        else
          if h_1172139764459223617 : n ≤ 1172139764459223617 then
            if h_1168830462307768853 : n ≤ 1168830462307768853 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07097 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07098 n (by omega) (by omega)
          else
            if h_1175458432803432331 : n ≤ 1175458432803432331 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07099 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07100 n (by omega) (by omega)
