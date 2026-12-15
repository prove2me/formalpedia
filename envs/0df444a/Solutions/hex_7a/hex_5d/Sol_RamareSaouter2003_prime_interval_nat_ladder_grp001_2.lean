-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp001
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:12:54.189843+00:00
-- url     : https://prove2.me/submissions/c8500ee8-157d-4427-bb86-43dda4bb2306

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_d8.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00001
import Theorems.hex_b9.hex_da.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00002
import Theorems.hex_6d.hex_6c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00003
import Theorems.hex_dc.hex_6c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00004
import Theorems.hex_f8.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00005
import Theorems.hex_18.hex_d9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00006
import Theorems.hex_b1.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00007
import Theorems.hex_a7.hex_15.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00008
import Theorems.hex_03.hex_d2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00009
import Theorems.hex_4c.hex_af.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00010
import Theorems.hex_c0.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00011
import Theorems.hex_32.hex_66.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00012
import Theorems.hex_dd.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00013
import Theorems.hex_b5.hex_fd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00014
import Theorems.hex_ac.hex_b4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00015
import Theorems.hex_a3.hex_da.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00016
import Theorems.hex_ab.hex_ab.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00017
import Theorems.hex_27.hex_93.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00018
import Theorems.hex_c3.hex_06.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00019
import Theorems.hex_ad.hex_a8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00020
import Theorems.hex_b3.hex_b4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00021
import Theorems.hex_50.hex_25.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00022
import Theorems.hex_78.hex_08.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00023
import Theorems.hex_53.hex_47.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00024
import Theorems.hex_88.hex_56.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00025
import Theorems.hex_2c.hex_b7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00026
import Theorems.hex_1b.hex_69.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00027
import Theorems.hex_0a.hex_4f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00028
import Theorems.hex_77.hex_9d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00029
import Theorems.hex_8a.hex_47.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00030
import Theorems.hex_91.hex_03.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00031
import Theorems.hex_16.hex_55.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00032
import Theorems.hex_32.hex_53.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00033
import Theorems.hex_0f.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00034
import Theorems.hex_63.hex_58.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00035
import Theorems.hex_82.hex_26.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00036
import Theorems.hex_68.hex_49.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00037
import Theorems.hex_3d.hex_73.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00038
import Theorems.hex_7a.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00039
import Theorems.hex_24.hex_92.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00040
import Theorems.hex_11.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00041
import Theorems.hex_31.hex_4d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00042
import Theorems.hex_98.hex_5d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00043
import Theorems.hex_13.hex_10.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00044
import Theorems.hex_67.hex_5b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00045
import Theorems.hex_93.hex_37.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00046
import Theorems.hex_fd.hex_c9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00047
import Theorems.hex_dd.hex_f9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00048
import Theorems.hex_83.hex_ab.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00049
import Theorems.hex_35.hex_64.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00050

theorem solution (n : Nat)
    (hn : 10726905041 < n) (hupper : n <= 11947020167) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_11319784031 : n ≤ 11319784031 then
    if h_11007325783 : n ≤ 11007325783 then
      if h_10866169333 : n ≤ 10866169333 then
        if h_10796302291 : n ≤ 10796302291 then
          if h_10749985501 : n ≤ 10749985501 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00001 n (by omega) (by omega)
          else
            if h_10773117877 : n ≤ 10773117877 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00002 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00003 n (by omega) (by omega)
        else
          if h_10819538963 : n ≤ 10819538963 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00004 n (by omega) (by omega)
          else
            if h_10842827921 : n ≤ 10842827921 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00005 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00006 n (by omega) (by omega)
      else
        if h_10936509413 : n ≤ 10936509413 then
          if h_10889563313 : n ≤ 10889563313 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00007 n (by omega) (by omega)
          else
            if h_10913009963 : n ≤ 10913009963 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00008 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00009 n (by omega) (by omega)
        else
          if h_10960061747 : n ≤ 10960061747 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00010 n (by omega) (by omega)
          else
            if h_10983667169 : n ≤ 10983667169 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00011 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00012 n (by omega) (by omega)
    else
      if h_11150401057 : n ≤ 11150401057 then
        if h_11078621929 : n ≤ 11078621929 then
          if h_11031037709 : n ≤ 11031037709 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00013 n (by omega) (by omega)
          else
            if h_11054803013 : n ≤ 11054803013 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00014 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00015 n (by omega) (by omega)
        else
          if h_11102494493 : n ≤ 11102494493 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00016 n (by omega) (by omega)
          else
            if h_11126420759 : n ≤ 11126420759 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00017 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00018 n (by omega) (by omega)
      else
        if h_11222666849 : n ≤ 11222666849 then
          if h_11174435423 : n ≤ 11174435423 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00019 n (by omega) (by omega)
          else
            if h_11198524003 : n ≤ 11198524003 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00020 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00021 n (by omega) (by omega)
        else
          if h_11271116053 : n ≤ 11271116053 then
            if h_11246864179 : n ≤ 11246864179 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00022 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00023 n (by omega) (by omega)
          else
            if h_11295422647 : n ≤ 11295422647 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00024 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00025 n (by omega) (by omega)
  else
    if h_11616444551 : n ≤ 11616444551 then
      if h_11467111027 : n ≤ 11467111027 then
        if h_11393198507 : n ≤ 11393198507 then
          if h_11344200409 : n ≤ 11344200409 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00026 n (by omega) (by omega)
          else
            if h_11368671871 : n ≤ 11368671871 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00027 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00028 n (by omega) (by omega)
        else
          if h_11417780483 : n ≤ 11417780483 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00029 n (by omega) (by omega)
          else
            if h_11442417941 : n ≤ 11442417941 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00030 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00031 n (by omega) (by omega)
      else
        if h_11541525239 : n ≤ 11541525239 then
          if h_11491859857 : n ≤ 11491859857 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00032 n (by omega) (by omega)
          else
            if h_11516664547 : n ≤ 11516664547 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00033 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00034 n (by omega) (by omega)
        else
          if h_11566442077 : n ≤ 11566442077 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00035 n (by omega) (by omega)
          else
            if h_11591415151 : n ≤ 11591415151 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00036 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00037 n (by omega) (by omega)
    else
      if h_11767813033 : n ≤ 11767813033 then
        if h_11691872657 : n ≤ 11691872657 then
          if h_11641530553 : n ≤ 11641530553 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00038 n (by omega) (by omega)
          else
            if h_11666673199 : n ≤ 11666673199 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00039 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00040 n (by omega) (by omega)
        else
          if h_11717129051 : n ≤ 11717129051 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00041 n (by omega) (by omega)
          else
            if h_11742442427 : n ≤ 11742442427 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00042 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00043 n (by omega) (by omega)
      else
        if h_11844269413 : n ≤ 11844269413 then
          if h_11793240971 : n ≤ 11793240971 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00044 n (by omega) (by omega)
          else
            if h_11818726397 : n ≤ 11818726397 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00045 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00046 n (by omega) (by omega)
        else
          if h_11895528761 : n ≤ 11895528761 then
            if h_11869870157 : n ≤ 11869870157 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00047 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00048 n (by omega) (by omega)
          else
            if h_11921245379 : n ≤ 11921245379 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00049 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00050 n (by omega) (by omega)
