-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_sgrp3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:56.251169+00:00
-- url     : https://prove2.me/submissions/0912647f-cdfb-4a9b-a8e8-b46e8469d494

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_92.hex_a2.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp089
import Theorems.hex_00.hex_3b.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp090
import Theorems.hex_ea.hex_58.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp091
import Theorems.hex_36.hex_70.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp092
import Theorems.hex_74.hex_24.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp093
import Theorems.hex_9f.hex_ac.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp094
import Theorems.hex_84.hex_dc.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp095
import Theorems.hex_e0.hex_1d.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp096
import Theorems.hex_37.hex_55.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp097
import Theorems.hex_d7.hex_f0.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp098
import Theorems.hex_02.hex_43.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp099
import Theorems.hex_f0.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp100
import Theorems.hex_29.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp101
import Theorems.hex_a7.hex_0b.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp102
import Theorems.hex_d7.hex_5d.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp103
import Theorems.hex_63.hex_da.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp104
import Theorems.hex_35.hex_1c.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp105
import Theorems.hex_ac.hex_53.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp106
import Theorems.hex_b3.hex_88.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp107
import Theorems.hex_fe.hex_12.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp108
import Theorems.hex_00.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp109
import Theorems.hex_5c.hex_e9.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp110
import Theorems.hex_e4.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp111
import Theorems.hex_b4.hex_cc.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp112
import Theorems.hex_f2.hex_8f.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp113
import Theorems.hex_25.hex_3e.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp114
import Theorems.hex_3c.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp115
import Theorems.hex_aa.hex_99.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp116
import Theorems.hex_72.hex_bc.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp117
import Theorems.hex_ca.hex_1d.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp118
import Theorems.hex_46.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp119
import Theorems.hex_46.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp120
import Theorems.hex_a5.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp121
import Theorems.hex_6e.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp122
import Theorems.hex_56.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp123
import Theorems.hex_a1.hex_59.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp124
import Theorems.hex_c7.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp125
import Theorems.hex_b5.hex_9d.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp126
import Theorems.hex_f7.hex_f0.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp127
import Theorems.hex_29.hex_ce.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp128
import Theorems.hex_99.hex_b7.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp129
import Theorems.hex_e9.hex_e2.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp130
import Theorems.hex_ee.hex_3b.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp131
import Theorems.hex_7a.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp132

theorem solution (n : Nat)
    (hn : 570899461905341 < n) (hupper : n <= 286750217619026779) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_12791132576439523 : n ≤ 12791132576439523 then
    if h_2701984647071959 : n ≤ 2701984647071959 then
      if h_1157209303635617 : n ≤ 1157209303635617 then
        if h_757347815694311 : n ≤ 757347815694311 then
          if h_657550128634237 : n ≤ 657550128634237 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp089 n (by omega) (by omega)
          else
            exact RamareSaouter2003.prime_interval_nat_ladder_grp090 n (by omega) (by omega)
        else
          if h_872308179808937 : n ≤ 872308179808937 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp091 n (by omega) (by omega)
          else
            if h_1004703773149963 : n ≤ 1004703773149963 then
              exact RamareSaouter2003.prime_interval_nat_ladder_grp092 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_grp093 n (by omega) (by omega)
      else
        if h_1768250287586501 : n ≤ 1768250287586501 then
          if h_1332869397939077 : n ≤ 1332869397939077 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp094 n (by omega) (by omega)
          else
            if h_1535198451695543 : n ≤ 1535198451695543 then
              exact RamareSaouter2003.prime_interval_nat_ladder_grp095 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_grp096 n (by omega) (by omega)
        else
          if h_2036672748741173 : n ≤ 2036672748741173 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp097 n (by omega) (by omega)
          else
            if h_2345869641159829 : n ≤ 2345869641159829 then
              exact RamareSaouter2003.prime_interval_nat_ladder_grp098 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_grp099 n (by omega) (by omega)
    else
      if h_5477696691841147 : n ≤ 5477696691841147 then
        if h_3584629562138893 : n ≤ 3584629562138893 then
          if h_3112164993040603 : n ≤ 3112164993040603 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp100 n (by omega) (by omega)
          else
            exact RamareSaouter2003.prime_interval_nat_ladder_grp101 n (by omega) (by omega)
        else
          if h_4128840276810539 : n ≤ 4128840276810539 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp102 n (by omega) (by omega)
          else
            if h_4755668462802073 : n ≤ 4755668462802073 then
              exact RamareSaouter2003.prime_interval_nat_ladder_grp103 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_grp104 n (by omega) (by omega)
      else
        if h_8370471890560501 : n ≤ 8370471890560501 then
          if h_6309300846480967 : n ≤ 6309300846480967 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp105 n (by omega) (by omega)
          else
            if h_7267171176941339 : n ≤ 7267171176941339 then
              exact RamareSaouter2003.prime_interval_nat_ladder_grp106 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_grp107 n (by omega) (by omega)
        else
          if h_9641307945289051 : n ≤ 9641307945289051 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp108 n (by omega) (by omega)
          else
            if h_11105084835698311 : n ≤ 11105084835698311 then
              exact RamareSaouter2003.prime_interval_nat_ladder_grp109 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_grp110 n (by omega) (by omega)
  else
    if h_60561120261956563 : n ≤ 60561120261956563 then
      if h_25933117750214453 : n ≤ 25933117750214453 then
        if h_16970173954204477 : n ≤ 16970173954204477 then
          if h_14733209110173557 : n ≤ 14733209110173557 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp111 n (by omega) (by omega)
          else
            exact RamareSaouter2003.prime_interval_nat_ladder_grp112 n (by omega) (by omega)
        else
          if h_19546801688263991 : n ≤ 19546801688263991 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp113 n (by omega) (by omega)
          else
            if h_22514638705499333 : n ≤ 22514638705499333 then
              exact RamareSaouter2003.prime_interval_nat_ladder_grp114 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_grp115 n (by omega) (by omega)
      else
        if h_39629926580993773 : n ≤ 39629926580993773 then
          if h_29870561433150253 : n ≤ 29870561433150253 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp116 n (by omega) (by omega)
          else
            if h_34405922531916673 : n ≤ 34405922531916673 then
              exact RamareSaouter2003.prime_interval_nat_ladder_grp117 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_grp118 n (by omega) (by omega)
        else
          if h_45647159062049219 : n ≤ 45647159062049219 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp119 n (by omega) (by omega)
          else
            if h_52577951070072157 : n ≤ 52577951070072157 then
              exact RamareSaouter2003.prime_interval_nat_ladder_grp120 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_grp121 n (by omega) (by omega)
    else
      if h_122786617740997081 : n ≤ 122786617740997081 then
        if h_80348244495624299 : n ≤ 80348244495624299 then
          if h_69756529594900877 : n ≤ 69756529594900877 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp122 n (by omega) (by omega)
          else
            exact RamareSaouter2003.prime_interval_nat_ladder_grp123 n (by omega) (by omega)
        else
          if h_92548121498906519 : n ≤ 92548121498906519 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp124 n (by omega) (by omega)
          else
            if h_106600483443424039 : n ≤ 106600483443424039 then
              exact RamareSaouter2003.prime_interval_nat_ladder_grp125 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_grp126 n (by omega) (by omega)
      else
        if h_187640393798056393 : n ≤ 187640393798056393 then
          if h_141430315807842023 : n ≤ 141430315807842023 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp127 n (by omega) (by omega)
          else
            if h_162905024672217103 : n ≤ 162905024672217103 then
              exact RamareSaouter2003.prime_interval_nat_ladder_grp128 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_grp129 n (by omega) (by omega)
        else
          if h_216131755642320989 : n ≤ 216131755642320989 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp130 n (by omega) (by omega)
          else
            if h_248949425222306737 : n ≤ 248949425222306737 then
              exact RamareSaouter2003.prime_interval_nat_ladder_grp131 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_grp132 n (by omega) (by omega)
