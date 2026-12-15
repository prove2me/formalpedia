-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp060
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:07.310211+00:00
-- url     : https://prove2.me/submissions/4673ed48-9ecb-459b-a9d6-21875477ee61

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_8e.hex_90.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02951
import Theorems.hex_3b.hex_50.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02952
import Theorems.hex_77.hex_4e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02953
import Theorems.hex_c7.hex_8f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02954
import Theorems.hex_dd.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02955
import Theorems.hex_43.hex_74.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02956
import Theorems.hex_96.hex_4d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02957
import Theorems.hex_c7.hex_61.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02958
import Theorems.hex_0d.hex_f8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02959
import Theorems.hex_0b.hex_03.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02960
import Theorems.hex_ee.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02961
import Theorems.hex_9b.hex_cd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02962
import Theorems.hex_00.hex_d4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02963
import Theorems.hex_c3.hex_c7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02964
import Theorems.hex_e5.hex_fc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02965
import Theorems.hex_1a.hex_39.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02966
import Theorems.hex_4a.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02967
import Theorems.hex_22.hex_e8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02968
import Theorems.hex_22.hex_00.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02969
import Theorems.hex_e9.hex_77.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02970
import Theorems.hex_1c.hex_b0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02971
import Theorems.hex_bc.hex_1a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02972
import Theorems.hex_30.hex_d3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02973
import Theorems.hex_b8.hex_73.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02974
import Theorems.hex_48.hex_c3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02975
import Theorems.hex_1b.hex_3c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02976
import Theorems.hex_02.hex_77.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02977
import Theorems.hex_86.hex_99.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02978
import Theorems.hex_14.hex_ea.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02979
import Theorems.hex_62.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02980
import Theorems.hex_d3.hex_2f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02981
import Theorems.hex_49.hex_a5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02982
import Theorems.hex_68.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02983
import Theorems.hex_09.hex_c9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02984
import Theorems.hex_e7.hex_74.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02985
import Theorems.hex_69.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02986
import Theorems.hex_af.hex_12.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02987
import Theorems.hex_93.hex_10.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02988
import Theorems.hex_be.hex_87.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02989
import Theorems.hex_12.hex_e3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02990
import Theorems.hex_6f.hex_31.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02991
import Theorems.hex_33.hex_0c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02992
import Theorems.hex_f3.hex_97.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02993
import Theorems.hex_21.hex_34.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02994
import Theorems.hex_77.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02995
import Theorems.hex_99.hex_45.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02996
import Theorems.hex_19.hex_be.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02997
import Theorems.hex_f7.hex_9f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02998
import Theorems.hex_bd.hex_37.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02999
import Theorems.hex_b4.hex_7c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03000

theorem solution (n : Nat)
    (hn : 13410251849639 < n) (hupper : n <= 15174303375743) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_14265035222521 : n ≤ 14265035222521 then
    if h_13813959326861 : n ≤ 13813959326861 then
      if h_13610608862819 : n ≤ 13610608862819 then
        if h_13510058944303 : n ≤ 13510058944303 then
          if h_13443438684811 : n ≤ 13443438684811 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02951 n (by omega) (by omega)
          else
            if h_13476707648557 : n ≤ 13476707648557 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02952 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02953 n (by omega) (by omega)
        else
          if h_13543492775663 : n ≤ 13543492775663 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02954 n (by omega) (by omega)
          else
            if h_13577009346949 : n ≤ 13577009346949 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02955 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02956 n (by omega) (by omega)
      else
        if h_13711907133761 : n ≤ 13711907133761 then
          if h_13644291528667 : n ≤ 13644291528667 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02957 n (by omega) (by omega)
          else
            if h_13678057550123 : n ≤ 13678057550123 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02958 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02959 n (by omega) (by omega)
        else
          if h_13745840486129 : n ≤ 13745840486129 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02960 n (by omega) (by omega)
          else
            if h_13779857814451 : n ≤ 13779857814451 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02961 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02962 n (by omega) (by omega)
    else
      if h_14020347965989 : n ≤ 14020347965989 then
        if h_13916771053373 : n ≤ 13916771053373 then
          if h_13848145231483 : n ≤ 13848145231483 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02963 n (by omega) (by omega)
          else
            if h_13882415737139 : n ≤ 13882415737139 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02964 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02965 n (by omega) (by omega)
        else
          if h_13951211389933 : n ≤ 13951211389933 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02966 n (by omega) (by omega)
          else
            if h_13985736957061 : n ≤ 13985736957061 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02967 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02968 n (by omega) (by omega)
      else
        if h_14124695759621 : n ≤ 14124695759621 then
          if h_14055044627861 : n ≤ 14055044627861 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02969 n (by omega) (by omega)
          else
            if h_14089827154861 : n ≤ 14089827154861 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02970 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02971 n (by omega) (by omega)
        else
          if h_14194692054317 : n ≤ 14194692054317 then
            if h_14159650654883 : n ≤ 14159650654883 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02972 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02973 n (by omega) (by omega)
          else
            if h_14229820172017 : n ≤ 14229820172017 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02974 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02975 n (by omega) (by omega)
  else
    if h_14694475433749 : n ≤ 14694475433749 then
      if h_14478163199729 : n ≤ 14478163199729 then
        if h_14371204124923 : n ≤ 14371204124923 then
          if h_14300337420893 : n ≤ 14300337420893 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02976 n (by omega) (by omega)
          else
            if h_14335726982963 : n ≤ 14335726982963 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02977 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02978 n (by omega) (by omega)
        else
          if h_14406769063429 : n ≤ 14406769063429 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02979 n (by omega) (by omega)
          else
            if h_14442422015729 : n ≤ 14442422015729 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02980 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02981 n (by omega) (by omega)
      else
        if h_14585918327683 : n ≤ 14585918327683 then
          if h_14513992833707 : n ≤ 14513992833707 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02982 n (by omega) (by omega)
          else
            if h_14549911136569 : n ≤ 14549911136569 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02983 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02984 n (by omega) (by omega)
        else
          if h_14622014627201 : n ≤ 14622014627201 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02985 n (by omega) (by omega)
          else
            if h_14658200255519 : n ≤ 14658200255519 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02986 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02987 n (by omega) (by omega)
    else
      if h_14914019499209 : n ≤ 14914019499209 then
        if h_14803840486597 : n ≤ 14803840486597 then
          if h_14730840383473 : n ≤ 14730840383473 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02988 n (by omega) (by omega)
          else
            if h_14767295326853 : n ≤ 14767295326853 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02989 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02990 n (by omega) (by omega)
        else
          if h_14840476085977 : n ≤ 14840476085977 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02991 n (by omega) (by omega)
          else
            if h_14877202348751 : n ≤ 14877202348751 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02992 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02993 n (by omega) (by omega)
      else
        if h_15025018529789 : n ≤ 15025018529789 then
          if h_14950927762567 : n ≤ 14950927762567 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02994 n (by omega) (by omega)
          else
            if h_14987927364083 : n ≤ 14987927364083 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02995 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02996 n (by omega) (by omega)
        else
          if h_15099476461021 : n ≤ 15099476461021 then
            if h_15062201486351 : n ≤ 15062201486351 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02997 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02998 n (by omega) (by omega)
          else
            if h_15136843681411 : n ≤ 15136843681411 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02999 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03000 n (by omega) (by omega)
