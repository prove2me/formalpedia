-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp122
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:34.44589+00:00
-- url     : https://prove2.me/submissions/ec05160b-8bfe-4718-88c1-36a156bca1e9

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_11.hex_30.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06051
import Theorems.hex_31.hex_02.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06052
import Theorems.hex_60.hex_ba.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06053
import Theorems.hex_3b.hex_82.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06054
import Theorems.hex_c2.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06055
import Theorems.hex_3c.hex_03.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06056
import Theorems.hex_30.hex_ca.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06057
import Theorems.hex_db.hex_5d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06058
import Theorems.hex_0a.hex_d0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06059
import Theorems.hex_54.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06060
import Theorems.hex_ae.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06061
import Theorems.hex_f5.hex_04.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06062
import Theorems.hex_8c.hex_20.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06063
import Theorems.hex_c2.hex_b5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06064
import Theorems.hex_2e.hex_35.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06065
import Theorems.hex_90.hex_98.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06066
import Theorems.hex_b1.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06067
import Theorems.hex_8a.hex_bf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06068
import Theorems.hex_7c.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06069
import Theorems.hex_eb.hex_6c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06070
import Theorems.hex_21.hex_a0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06071
import Theorems.hex_8f.hex_30.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06072
import Theorems.hex_ed.hex_7e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06073
import Theorems.hex_fe.hex_80.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06074
import Theorems.hex_72.hex_d7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06075
import Theorems.hex_72.hex_af.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06076
import Theorems.hex_1c.hex_de.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06077
import Theorems.hex_6f.hex_d2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06078
import Theorems.hex_78.hex_0b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06079
import Theorems.hex_ab.hex_03.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06080
import Theorems.hex_cd.hex_49.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06081
import Theorems.hex_d7.hex_d3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06082
import Theorems.hex_67.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06083
import Theorems.hex_47.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06084
import Theorems.hex_7b.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06085
import Theorems.hex_7f.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06086
import Theorems.hex_ec.hex_34.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06087
import Theorems.hex_87.hex_fe.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06088
import Theorems.hex_6d.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06089
import Theorems.hex_78.hex_84.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06090
import Theorems.hex_37.hex_dd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06091
import Theorems.hex_79.hex_6a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06092
import Theorems.hex_41.hex_ab.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06093
import Theorems.hex_32.hex_ce.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06094
import Theorems.hex_1e.hex_5b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06095
import Theorems.hex_c1.hex_39.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06096
import Theorems.hex_a8.hex_06.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06097
import Theorems.hex_56.hex_09.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06098
import Theorems.hex_c9.hex_84.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06099
import Theorems.hex_a9.hex_e7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06100

theorem solution (n : Nat)
    (hn : 60561120261956563 < n) (hupper : n <= 69756529594900877) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_64996348123618231 : n ≤ 64996348123618231 then
    if h_62650913598565913 : n ≤ 62650913598565913 then
      if h_61597109338623431 : n ≤ 61597109338623431 then
        if h_61076938277168599 : n ≤ 61076938277168599 then
          if h_60732586217941307 : n ≤ 60732586217941307 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06051 n (by omega) (by omega)
          else
            if h_60904520101672217 : n ≤ 60904520101672217 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06052 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06053 n (by omega) (by omega)
        else
          if h_61249855545835757 : n ≤ 61249855545835757 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06054 n (by omega) (by omega)
          else
            if h_61423244744169409 : n ≤ 61423244744169409 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06055 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06056 n (by omega) (by omega)
      else
        if h_62121785105651191 : n ≤ 62121785105651191 then
          if h_61771504013285603 : n ≤ 61771504013285603 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06057 n (by omega) (by omega)
          else
            if h_61946397058947827 : n ≤ 61946397058947827 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06058 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06059 n (by omega) (by omega)
        else
          if h_62297670176331131 : n ≤ 62297670176331131 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06060 n (by omega) (by omega)
          else
            if h_62474033829907937 : n ≤ 62474033829907937 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06061 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06062 n (by omega) (by omega)
    else
      if h_63722713798929739 : n ≤ 63722713798929739 then
        if h_63184542742178677 : n ≤ 63184542742178677 then
          if h_62828297084941189 : n ≤ 62828297084941189 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06063 n (by omega) (by omega)
          else
            if h_63006177304667921 : n ≤ 63006177304667921 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06064 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06065 n (by omega) (by omega)
        else
          if h_63363426119211121 : n ≤ 63363426119211121 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06066 n (by omega) (by omega)
          else
            if h_63542815442155919 : n ≤ 63542815442155919 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06067 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06068 n (by omega) (by omega)
      else
        if h_64265467871960903 : n ≤ 64265467871960903 then
          if h_63903125322254893 : n ≤ 63903125322254893 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06069 n (by omega) (by omega)
          else
            if h_64084043503322561 : n ≤ 64084043503322561 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06070 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06071 n (by omega) (by omega)
        else
          if h_64629860348061857 : n ≤ 64629860348061857 then
            if h_64447399501635979 : n ≤ 64447399501635979 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06072 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06073 n (by omega) (by omega)
          else
            if h_64812844875478823 : n ≤ 64812844875478823 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06074 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06075 n (by omega) (by omega)
  else
    if h_67239243324550217 : n ≤ 67239243324550217 then
      if h_66108287459192591 : n ≤ 66108287459192591 then
        if h_65549953521732041 : n ≤ 65549953521732041 then
          if h_65180353297960391 : n ≤ 65180353297960391 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06076 n (by omega) (by omega)
          else
            if h_65364891124289917 : n ≤ 65364891124289917 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06077 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06078 n (by omega) (by omega)
        else
          if h_65735535432455221 : n ≤ 65735535432455221 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06079 n (by omega) (by omega)
          else
            if h_65921651858426993 : n ≤ 65921651858426993 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06080 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06081 n (by omega) (by omega)
      else
        if h_66671365189269259 : n ≤ 66671365189269259 then
          if h_66295452093006049 : n ≤ 66295452093006049 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06082 n (by omega) (by omega)
          else
            if h_66483142229433443 : n ≤ 66483142229433443 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06083 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06084 n (by omega) (by omega)
        else
          if h_66860131923925969 : n ≤ 66860131923925969 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06085 n (by omega) (by omega)
          else
            if h_67049425944956321 : n ≤ 67049425944956321 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06086 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06087 n (by omega) (by omega)
    else
      if h_68389584137515141 : n ≤ 68389584137515141 then
        if h_67811967606190261 : n ≤ 67811967606190261 then
          if h_67429606798973183 : n ≤ 67429606798973183 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06088 n (by omega) (by omega)
          else
            if h_67620516605135189 : n ≤ 67620516605135189 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06089 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06090 n (by omega) (by omega)
        else
          if h_68003960458315117 : n ≤ 68003960458315117 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06091 n (by omega) (by omega)
          else
            if h_68196498915789793 : n ≤ 68196498915789793 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06092 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06093 n (by omega) (by omega)
      else
        if h_68972105280885133 : n ≤ 68972105280885133 then
          if h_68583211530694361 : n ≤ 68583211530694361 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06094 n (by omega) (by omega)
          else
            if h_68777388528762787 : n ≤ 68777388528762787 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06095 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06096 n (by omega) (by omega)
        else
          if h_69363214657717457 : n ≤ 69363214657717457 then
            if h_69167383424118659 : n ≤ 69167383424118659 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06097 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06098 n (by omega) (by omega)
          else
            if h_69559592814234469 : n ≤ 69559592814234469 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06099 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06100 n (by omega) (by omega)
