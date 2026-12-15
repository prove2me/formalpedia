-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_sgrp1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:56.29726+00:00
-- url     : https://prove2.me/submissions/fc937a3f-e3e4-4420-bd76-b734af7ce8d9

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_7a.hex_5d.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp001
import Theorems.hex_84.hex_82.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp002
import Theorems.hex_86.hex_20.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp003
import Theorems.hex_de.hex_5e.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp004
import Theorems.hex_f7.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp005
import Theorems.hex_d3.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp006
import Theorems.hex_52.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp007
import Theorems.hex_e8.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp008
import Theorems.hex_23.hex_8a.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp009
import Theorems.hex_2b.hex_4b.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp010
import Theorems.hex_7b.hex_13.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp011
import Theorems.hex_06.hex_de.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp012
import Theorems.hex_22.hex_94.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp013
import Theorems.hex_89.hex_04.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp014
import Theorems.hex_78.hex_88.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp015
import Theorems.hex_ee.hex_0f.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp016
import Theorems.hex_01.hex_d2.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp017
import Theorems.hex_96.hex_d3.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp018
import Theorems.hex_6b.hex_36.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp019
import Theorems.hex_f6.hex_3e.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp020
import Theorems.hex_b6.hex_43.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp021
import Theorems.hex_db.hex_02.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp022
import Theorems.hex_f0.hex_f1.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp023
import Theorems.hex_ba.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp024
import Theorems.hex_55.hex_f1.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp025
import Theorems.hex_56.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp026
import Theorems.hex_6a.hex_dd.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp027
import Theorems.hex_eb.hex_66.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp028
import Theorems.hex_52.hex_60.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp029
import Theorems.hex_a2.hex_ec.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp030
import Theorems.hex_4e.hex_5d.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp031
import Theorems.hex_84.hex_93.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp032
import Theorems.hex_fb.hex_22.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp033
import Theorems.hex_5b.hex_5e.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp034
import Theorems.hex_91.hex_c4.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp035
import Theorems.hex_6d.hex_1b.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp036
import Theorems.hex_2f.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp037
import Theorems.hex_28.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp038
import Theorems.hex_ab.hex_5b.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp039
import Theorems.hex_6c.hex_e3.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp040
import Theorems.hex_4e.hex_a5.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp041
import Theorems.hex_dd.hex_c8.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp042
import Theorems.hex_df.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp043
import Theorems.hex_86.hex_37.Thm_RamareSaouter2003_prime_interval_nat_ladder_grp044

theorem solution (n : Nat)
    (hn : 10726905041 < n) (hupper : n <= 2082320379773) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_129985561751 : n ≤ 129985561751 then
    if h_36137549639 : n ≤ 36137549639 then
      if h_18481081387 : n ≤ 18481081387 then
        if h_13313012261 : n ≤ 13313012261 then
          if h_11947020167 : n ≤ 11947020167 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp001 n (by omega) (by omega)
          else
            exact RamareSaouter2003.prime_interval_nat_ladder_grp002 n (by omega) (by omega)
        else
          if h_14843139557 : n ≤ 14843139557 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp003 n (by omega) (by omega)
          else
            if h_16558044781 : n ≤ 16558044781 then
              exact RamareSaouter2003.prime_interval_nat_ladder_grp004 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_grp005 n (by omega) (by omega)
      else
        if h_25781257687 : n ≤ 25781257687 then
          if h_20638678393 : n ≤ 20638678393 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp006 n (by omega) (by omega)
          else
            if h_23060765993 : n ≤ 23060765993 then
              exact RamareSaouter2003.prime_interval_nat_ladder_grp007 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_grp008 n (by omega) (by omega)
        else
          if h_28838600017 : n ≤ 28838600017 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp009 n (by omega) (by omega)
          else
            if h_32276278889 : n ≤ 32276278889 then
              exact RamareSaouter2003.prime_interval_nat_ladder_grp010 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_grp011 n (by omega) (by omega)
    else
      if h_63861919811 : n ≤ 63861919811 then
        if h_45340845131 : n ≤ 45340845131 then
          if h_40472556721 : n ≤ 40472556721 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp012 n (by omega) (by omega)
          else
            exact RamareSaouter2003.prime_interval_nat_ladder_grp013 n (by omega) (by omega)
        else
          if h_50809618939 : n ≤ 50809618939 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp014 n (by omega) (by omega)
          else
            if h_56954749447 : n ≤ 56954749447 then
              exact RamareSaouter2003.prime_interval_nat_ladder_grp015 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_grp016 n (by omega) (by omega)
      else
        if h_90188138827 : n ≤ 90188138827 then
          if h_71627919427 : n ≤ 71627919427 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp017 n (by omega) (by omega)
          else
            if h_80362118567 : n ≤ 80362118567 then
              exact RamareSaouter2003.prime_interval_nat_ladder_grp018 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_grp019 n (by omega) (by omega)
        else
          if h_101332544893 : n ≤ 101332544893 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp020 n (by omega) (by omega)
          else
            if h_114760011811 : n ≤ 114760011811 then
              exact RamareSaouter2003.prime_interval_nat_ladder_grp021 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_grp022 n (by omega) (by omega)
  else
    if h_516674572321 : n ≤ 516674572321 then
      if h_242864356649 : n ≤ 242864356649 then
        if h_166837303537 : n ≤ 166837303537 then
          if h_147252479863 : n ≤ 147252479863 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp023 n (by omega) (by omega)
          else
            exact RamareSaouter2003.prime_interval_nat_ladder_grp024 n (by omega) (by omega)
        else
          if h_189054413519 : n ≤ 189054413519 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp025 n (by omega) (by omega)
          else
            if h_214261267621 : n ≤ 214261267621 then
              exact RamareSaouter2003.prime_interval_nat_ladder_grp026 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_grp027 n (by omega) (by omega)
      else
        if h_354000949151 : n ≤ 354000949151 then
          if h_275326001903 : n ≤ 275326001903 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp028 n (by omega) (by omega)
          else
            if h_312172099721 : n ≤ 312172099721 then
              exact RamareSaouter2003.prime_interval_nat_ladder_grp029 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_grp030 n (by omega) (by omega)
        else
          if h_401493320309 : n ≤ 401493320309 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp031 n (by omega) (by omega)
          else
            if h_455423937959 : n ≤ 455423937959 then
              exact RamareSaouter2003.prime_interval_nat_ladder_grp032 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_grp033 n (by omega) (by omega)
    else
      if h_973153707433 : n ≤ 973153707433 then
        if h_665289962371 : n ≤ 665289962371 then
          if h_586248983429 : n ≤ 586248983429 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp034 n (by omega) (by omega)
          else
            exact RamareSaouter2003.prime_interval_nat_ladder_grp035 n (by omega) (by omega)
        else
          if h_755098777861 : n ≤ 755098777861 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp036 n (by omega) (by omega)
          else
            if h_857157375181 : n ≤ 857157375181 then
              exact RamareSaouter2003.prime_interval_nat_ladder_grp037 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_grp038 n (by omega) (by omega)
      else
        if h_1424081223991 : n ≤ 1424081223991 then
          if h_1104932290381 : n ≤ 1104932290381 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp039 n (by omega) (by omega)
          else
            if h_1254452690677 : n ≤ 1254452690677 then
              exact RamareSaouter2003.prime_interval_nat_ladder_grp040 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_grp041 n (by omega) (by omega)
        else
          if h_1616505218459 : n ≤ 1616505218459 then
            exact RamareSaouter2003.prime_interval_nat_ladder_grp042 n (by omega) (by omega)
          else
            if h_1834768879973 : n ≤ 1834768879973 then
              exact RamareSaouter2003.prime_interval_nat_ladder_grp043 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_grp044 n (by omega) (by omega)
