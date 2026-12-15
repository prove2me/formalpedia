-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp161
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:01.205565+00:00
-- url     : https://prove2.me/submissions/c3ccf744-a9b6-4d0d-92be-c69b9a8917e7

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_67.hex_ca.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07983
import Theorems.hex_6d.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07984
import Theorems.hex_6f.hex_60.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07985
import Theorems.hex_ed.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07986
import Theorems.hex_92.hex_cd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07987
import Theorems.hex_8c.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07988
import Theorems.hex_b2.hex_25.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07989
import Theorems.hex_d3.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07990
import Theorems.hex_4d.hex_9d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07991
import Theorems.hex_db.hex_e1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07992
import Theorems.hex_f4.hex_3c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07993
import Theorems.hex_d7.hex_69.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07994
import Theorems.hex_05.hex_1b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07995
import Theorems.hex_d9.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07996
import Theorems.hex_0f.hex_43.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07997
import Theorems.hex_78.hex_76.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07998
import Theorems.hex_a1.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07999
import Theorems.hex_3c.hex_1f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08000
import Theorems.hex_be.hex_b5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08001
import Theorems.hex_1e.hex_d0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08002
import Theorems.hex_7b.hex_bf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08003
import Theorems.hex_99.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08004
import Theorems.hex_d4.hex_c6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08005
import Theorems.hex_da.hex_f4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08006
import Theorems.hex_7d.hex_eb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08007
import Theorems.hex_3c.hex_be.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08008
import Theorems.hex_c2.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08009
import Theorems.hex_61.hex_0d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08010
import Theorems.hex_20.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08011
import Theorems.hex_22.hex_8b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08012
import Theorems.hex_0d.hex_16.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08013
import Theorems.hex_ef.hex_df.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08014
import Theorems.hex_83.hex_0a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08015
import Theorems.hex_17.hex_e1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08016
import Theorems.hex_06.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08017
import Theorems.hex_c7.hex_71.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08018
import Theorems.hex_bd.hex_6b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08019
import Theorems.hex_75.hex_f9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08020
import Theorems.hex_a1.hex_48.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08021
import Theorems.hex_ad.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08022
import Theorems.hex_e8.hex_be.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08023
import Theorems.hex_bd.hex_6b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08024
import Theorems.hex_59.hex_e8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08025
import Theorems.hex_9f.hex_71.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08026
import Theorems.hex_11.hex_97.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08027
import Theorems.hex_6d.hex_6e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08028
import Theorems.hex_e9.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08029
import Theorems.hex_9a.hex_79.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08030
import Theorems.hex_9d.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08031

theorem solution (n : Nat)
    (hn : 14269908471619535531 < n) (hupper : n <= 16390314104476856209) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_15271801284184879387 : n ≤ 15271801284184879387 then
    if h_14762357600579079871 : n ≤ 14762357600579079871 then
      if h_14514044301265969321 : n ≤ 14514044301265969321 then
        if h_14391459288117049777 : n ≤ 14391459288117049777 then
          if h_14310310870821001889 : n ≤ 14310310870821001889 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07983 n (by omega) (by omega)
          else
            if h_14350827723683880967 : n ≤ 14350827723683880967 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07984 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07985 n (by omega) (by omega)
        else
          if h_14432204888938689227 : n ≤ 14432204888938689227 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07986 n (by omega) (by omega)
          else
            if h_14473066820212510519 : n ≤ 14473066820212510519 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07987 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07988 n (by omega) (by omega)
      else
        if h_14637674411326848767 : n ≤ 14637674411326848767 then
          if h_14555137921307939533 : n ≤ 14555137921307939533 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07989 n (by omega) (by omega)
          else
            if h_14596347995587320271 : n ≤ 14596347995587320271 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07990 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07991 n (by omega) (by omega)
        else
          if h_14679118112268031157 : n ≤ 14679118112268031157 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07992 n (by omega) (by omega)
          else
            if h_14720679048889350167 : n ≤ 14720679048889350167 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07993 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07994 n (by omega) (by omega)
    else
      if h_15014918739926099567 : n ≤ 15014918739926099567 then
        if h_14888102581408030693 : n ≤ 14888102581408030693 then
          if h_14804153761962378461 : n ≤ 14804153761962378461 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07995 n (by omega) (by omega)
          else
            if h_14846068799674940263 : n ≤ 14846068799674940263 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07996 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07997 n (by omega) (by omega)
        else
          if h_14930255281222193191 : n ≤ 14930255281222193191 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07998 n (by omega) (by omega)
          else
            if h_14972527244191140941 : n ≤ 14972527244191140941 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07999 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08000 n (by omega) (by omega)
      else
        if h_15142815341642308361 : n ≤ 15142815341642308361 then
          if h_15057430540609381013 : n ≤ 15057430540609381013 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08001 n (by omega) (by omega)
          else
            if h_15100062700166024341 : n ≤ 15100062700166024341 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08002 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08003 n (by omega) (by omega)
        else
          if h_15185689258373044651 : n ≤ 15185689258373044651 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08004 n (by omega) (by omega)
          else
            if h_15228684192908482963 : n ≤ 15228684192908482963 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08005 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08006 n (by omega) (by omega)
  else
    if h_15798826682548590827 : n ≤ 15798826682548590827 then
      if h_15533079237488244037 : n ≤ 15533079237488244037 then
        if h_15401886157403916481 : n ≤ 15401886157403916481 then
          if h_15315040417339063253 : n ≤ 15315040417339063253 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08007 n (by omega) (by omega)
          else
            if h_15358401874179732787 : n ≤ 15358401874179732787 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08008 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08009 n (by omega) (by omega)
        else
          if h_15445493614295482483 : n ≤ 15445493614295482483 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08010 n (by omega) (by omega)
          else
            if h_15489224529924177559 : n ≤ 15489224529924177559 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08011 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08012 n (by omega) (by omega)
      else
        if h_15665389585041363439 : n ≤ 15665389585041363439 then
          if h_15577058006919041683 : n ≤ 15577058006919041683 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08013 n (by omega) (by omega)
          else
            if h_15621161386612046921 : n ≤ 15621161386612046921 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08014 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08015 n (by omega) (by omega)
        else
          if h_15709743081669687307 : n ≤ 15709743081669687307 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08016 n (by omega) (by omega)
          else
            if h_15754221927181151809 : n ≤ 15754221927181151809 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08017 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08018 n (by omega) (by omega)
    else
      if h_16069120641075406439 : n ≤ 16069120641075406439 then
        if h_15933400752715994903 : n ≤ 15933400752715994903 then
          if h_15843557845043213213 : n ≤ 15843557845043213213 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08019 n (by omega) (by omega)
          else
            if h_15888415778604756263 : n ≤ 15888415778604756263 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08020 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08021 n (by omega) (by omega)
        else
          if h_15978512773415347213 : n ≤ 15978512773415347213 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08022 n (by omega) (by omega)
          else
            if h_16023752677663978967 : n ≤ 16023752677663978967 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08023 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08024 n (by omega) (by omega)
      else
        if h_16205996910550782989 : n ≤ 16205996910550782989 then
          if h_16114617232935139543 : n ≤ 16114617232935139543 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08025 n (by omega) (by omega)
          else
            if h_16160242588501649633 : n ≤ 16160242588501649633 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08026 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08027 n (by omega) (by omega)
        else
          if h_16297894842467947003 : n ≤ 16297894842467947003 then
            if h_16251881043084108001 : n ≤ 16251881043084108001 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08028 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08029 n (by omega) (by omega)
          else
            if h_16344039117479780521 : n ≤ 16344039117479780521 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08030 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08031 n (by omega) (by omega)
