-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp059
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:07.3672+00:00
-- url     : https://prove2.me/submissions/b2b07d8d-2071-4c22-9b22-3dd2b6ef0801

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_c0.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02901
import Theorems.hex_84.hex_54.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02902
import Theorems.hex_ba.hex_63.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02903
import Theorems.hex_26.hex_a8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02904
import Theorems.hex_e1.hex_95.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02905
import Theorems.hex_50.hex_36.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02906
import Theorems.hex_74.hex_a0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02907
import Theorems.hex_95.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02908
import Theorems.hex_3b.hex_96.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02909
import Theorems.hex_c8.hex_d8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02910
import Theorems.hex_01.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02911
import Theorems.hex_e6.hex_82.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02912
import Theorems.hex_c2.hex_08.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02913
import Theorems.hex_9b.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02914
import Theorems.hex_d9.hex_3c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02915
import Theorems.hex_81.hex_b2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02916
import Theorems.hex_45.hex_06.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02917
import Theorems.hex_02.hex_de.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02918
import Theorems.hex_4d.hex_ef.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02919
import Theorems.hex_c4.hex_70.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02920
import Theorems.hex_14.hex_9e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02921
import Theorems.hex_9e.hex_72.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02922
import Theorems.hex_97.hex_ef.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02923
import Theorems.hex_f8.hex_0c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02924
import Theorems.hex_a8.hex_ea.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02925
import Theorems.hex_f2.hex_0f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02926
import Theorems.hex_04.hex_55.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02927
import Theorems.hex_40.hex_88.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02928
import Theorems.hex_d5.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02929
import Theorems.hex_77.hex_46.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02930
import Theorems.hex_55.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02931
import Theorems.hex_ba.hex_6b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02932
import Theorems.hex_1b.hex_d0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02933
import Theorems.hex_c0.hex_74.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02934
import Theorems.hex_aa.hex_24.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02935
import Theorems.hex_ff.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02936
import Theorems.hex_46.hex_ba.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02937
import Theorems.hex_48.hex_b5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02938
import Theorems.hex_b0.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02939
import Theorems.hex_53.hex_f0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02940
import Theorems.hex_95.hex_4c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02941
import Theorems.hex_9f.hex_bb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02942
import Theorems.hex_07.hex_1a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02943
import Theorems.hex_da.hex_d8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02944
import Theorems.hex_76.hex_07.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02945
import Theorems.hex_ed.hex_cb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02946
import Theorems.hex_d5.hex_6b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02947
import Theorems.hex_34.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02948
import Theorems.hex_86.hex_86.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02949
import Theorems.hex_8e.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02950

theorem solution (n : Nat)
    (hn : 11851275819517 < n) (hupper : n <= 13410251849639) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_12606688442251 : n ≤ 12606688442251 then
    if h_12208051271243 : n ≤ 12208051271243 then
      if h_12028340818103 : n ≤ 12028340818103 then
        if h_11939480084431 : n ≤ 11939480084431 then
          if h_11880604600339 : n ≤ 11880604600339 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02901 n (by omega) (by omega)
          else
            if h_11910005962061 : n ≤ 11910005962061 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02902 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02903 n (by omega) (by omega)
        else
          if h_11969027147461 : n ≤ 11969027147461 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02904 n (by omega) (by omega)
          else
            if h_11998647331669 : n ≤ 11998647331669 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02905 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02906 n (by omega) (by omega)
      else
        if h_12117862906291 : n ≤ 12117862906291 then
          if h_12058107788021 : n ≤ 12058107788021 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02907 n (by omega) (by omega)
          else
            if h_12087948423281 : n ≤ 12087948423281 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02908 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02909 n (by omega) (by omega)
        else
          if h_12147851419633 : n ≤ 12147851419633 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02910 n (by omega) (by omega)
          else
            if h_12177914146793 : n ≤ 12177914146793 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02911 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02912 n (by omega) (by omega)
    else
      if h_12390446704021 : n ≤ 12390446704021 then
        if h_12298910871991 : n ≤ 12298910871991 then
          if h_12238262977123 : n ≤ 12238262977123 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02913 n (by omega) (by omega)
          else
            if h_12268549449061 : n ≤ 12268549449061 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02914 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02915 n (by omega) (by omega)
        else
          if h_12329347431469 : n ≤ 12329347431469 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02916 n (by omega) (by omega)
          else
            if h_12359859313231 : n ≤ 12359859313231 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02917 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02918 n (by omega) (by omega)
      else
        if h_12482663800361 : n ≤ 12482663800361 then
          if h_12421109790413 : n ≤ 12421109790413 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02919 n (by omega) (by omega)
          else
            if h_12451848759967 : n ≤ 12451848759967 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02920 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02921 n (by omega) (by omega)
        else
          if h_12544522847047 : n ≤ 12544522847047 then
            if h_12513555099737 : n ≤ 12513555099737 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02922 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02923 n (by omega) (by omega)
          else
            if h_12575567231281 : n ≤ 12575567231281 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02924 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02925 n (by omega) (by omega)
  else
    if h_12986205131803 : n ≤ 12986205131803 then
      if h_12795039747493 : n ≤ 12795039747493 then
        if h_12700514938513 : n ≤ 12700514938513 then
          if h_12637886669899 : n ≤ 12637886669899 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02926 n (by omega) (by omega)
          else
            if h_12669162105001 : n ≤ 12669162105001 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02927 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02928 n (by omega) (by omega)
        else
          if h_12731945362079 : n ≤ 12731945362079 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02929 n (by omega) (by omega)
          else
            if h_12763453567619 : n ≤ 12763453567619 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02930 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02931 n (by omega) (by omega)
      else
        if h_12890268066721 : n ≤ 12890268066721 then
          if h_12826704095033 : n ≤ 12826704095033 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02932 n (by omega) (by omega)
          else
            if h_12858446803441 : n ≤ 12858446803441 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02933 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02934 n (by omega) (by omega)
        else
          if h_12922168079143 : n ≤ 12922168079143 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02935 n (by omega) (by omega)
          else
            if h_12954147035773 : n ≤ 12954147035773 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02936 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02937 n (by omega) (by omega)
    else
      if h_13180226638541 : n ≤ 13180226638541 then
        if h_13082856217471 : n ≤ 13082856217471 then
          if h_13018342563043 : n ≤ 13018342563043 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02938 n (by omega) (by omega)
          else
            if h_13050559526021 : n ≤ 13050559526021 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02939 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02940 n (by omega) (by omega)
        else
          if h_13115232834827 : n ≤ 13115232834827 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02941 n (by omega) (by omega)
          else
            if h_13147689575729 : n ≤ 13147689575729 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02942 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02943 n (by omega) (by omega)
      else
        if h_13278321748381 : n ≤ 13278321748381 then
          if h_13212844221947 : n ≤ 13212844221947 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02944 n (by omega) (by omega)
          else
            if h_13245542525317 : n ≤ 13245542525317 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02945 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02946 n (by omega) (by omega)
        else
          if h_13344123754961 : n ≤ 13344123754961 then
            if h_13311182091349 : n ≤ 13311182091349 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02947 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02948 n (by omega) (by omega)
          else
            if h_13377146940541 : n ≤ 13377146940541 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02949 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02950 n (by omega) (by omega)
