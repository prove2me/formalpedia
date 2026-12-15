-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp158
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:01.310683+00:00
-- url     : https://prove2.me/submissions/67cf28d4-5411-4d9c-8a0d-775e4f4f2b3b

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_4a.hex_2a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07836
import Theorems.hex_ba.hex_0e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07837
import Theorems.hex_dc.hex_f4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07838
import Theorems.hex_8c.hex_74.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07839
import Theorems.hex_27.hex_df.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07840
import Theorems.hex_95.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07841
import Theorems.hex_ff.hex_24.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07842
import Theorems.hex_5c.hex_84.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07843
import Theorems.hex_a2.hex_b0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07844
import Theorems.hex_78.hex_59.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07845
import Theorems.hex_e4.hex_2d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07846
import Theorems.hex_30.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07847
import Theorems.hex_09.hex_98.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07848
import Theorems.hex_2f.hex_e3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07849
import Theorems.hex_75.hex_f3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07850
import Theorems.hex_ee.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07851
import Theorems.hex_33.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07852
import Theorems.hex_25.hex_f5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07853
import Theorems.hex_66.hex_30.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07854
import Theorems.hex_df.hex_8c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07855
import Theorems.hex_5f.hex_65.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07856
import Theorems.hex_bc.hex_be.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07857
import Theorems.hex_75.hex_e5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07858
import Theorems.hex_86.hex_13.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07859
import Theorems.hex_12.hex_9f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07860
import Theorems.hex_d1.hex_59.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07861
import Theorems.hex_52.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07862
import Theorems.hex_10.hex_63.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07863
import Theorems.hex_29.hex_d6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07864
import Theorems.hex_89.hex_f5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07865
import Theorems.hex_b1.hex_16.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07866
import Theorems.hex_50.hex_02.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07867
import Theorems.hex_1b.hex_aa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07868
import Theorems.hex_b8.hex_49.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07869
import Theorems.hex_46.hex_0b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07870
import Theorems.hex_a2.hex_83.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07871
import Theorems.hex_a5.hex_d6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07872
import Theorems.hex_7a.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07873
import Theorems.hex_54.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07874
import Theorems.hex_b7.hex_a6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07875
import Theorems.hex_c8.hex_61.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07876
import Theorems.hex_13.hex_6b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07877
import Theorems.hex_79.hex_41.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07878
import Theorems.hex_a6.hex_55.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07879
import Theorems.hex_ec.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07880
import Theorems.hex_98.hex_41.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07881
import Theorems.hex_78.hex_02.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07882
import Theorems.hex_41.hex_72.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07883
import Theorems.hex_6c.hex_e8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07884

theorem solution (n : Nat)
    (hn : 9417226134267899261 < n) (hupper : n <= 10816557704663328019) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_10078412127782857951 : n ≤ 10078412127782857951 then
    if h_9742211642193383989 : n ≤ 9742211642193383989 then
      if h_9578340515648631959 : n ≤ 9578340515648631959 then
        if h_9497441892117124613 : n ≤ 9497441892117124613 then
          if h_9443889190029117899 : n ≤ 9443889190029117899 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07836 n (by omega) (by omega)
          else
            if h_9470627734536867127 : n ≤ 9470627734536867127 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07837 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07838 n (by omega) (by omega)
        else
          if h_9524331988797121787 : n ≤ 9524331988797121787 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07839 n (by omega) (by omega)
          else
            if h_9551298031738019203 : n ≤ 9551298031738019203 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07840 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07841 n (by omega) (by omega)
      else
        if h_9659928550671952187 : n ≤ 9659928550671952187 then
          if h_9605459727439632701 : n ≤ 9605459727439632701 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07842 n (by omega) (by omega)
          else
            if h_9632655724184633911 : n ≤ 9632655724184633911 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07843 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07844 n (by omega) (by omega)
        else
          if h_9687278743667192659 : n ≤ 9687278743667192659 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07845 n (by omega) (by omega)
          else
            if h_9714706392347152909 : n ≤ 9714706392347152909 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07846 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07847 n (by omega) (by omega)
    else
      if h_9908885839438158383 : n ≤ 9908885839438158383 then
        if h_9825194949081652087 : n ≤ 9825194949081652087 then
          if h_9769794170465605253 : n ≤ 9769794170465605253 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07848 n (by omega) (by omega)
          else
            if h_9797455417631539201 : n ≤ 9797455417631539201 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07849 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07850 n (by omega) (by omega)
        else
          if h_9853013082022174451 : n ≤ 9853013082022174451 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07851 n (by omega) (by omega)
          else
            if h_9880909983740555129 : n ≤ 9880909983740555129 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07852 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07853 n (by omega) (by omega)
      else
        if h_9993289498940636593 : n ≤ 9993289498940636593 then
          if h_9936940898967072967 : n ≤ 9936940898967072967 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07854 n (by omega) (by omega)
          else
            if h_9965075425666732559 : n ≤ 9965075425666732559 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07855 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07856 n (by omega) (by omega)
        else
          if h_10021583534396687047 : n ≤ 10021583534396687047 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07857 n (by omega) (by omega)
          else
            if h_10049957645011826197 : n ≤ 10049957645011826197 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07858 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07859 n (by omega) (by omega)
  else
    if h_10426214637193716143 : n ≤ 10426214637193716143 then
      if h_10250838249797675683 : n ≤ 10250838249797675683 then
        if h_10164259877957841529 : n ≤ 10164259877957841529 then
          if h_10106947203775341211 : n ≤ 10106947203775341211 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07860 n (by omega) (by omega)
          else
            if h_10135563025155574049 : n ≤ 10135563025155574049 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07861 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07862 n (by omega) (by omega)
        else
          if h_10193037876541546549 : n ≤ 10193037876541546549 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07863 n (by omega) (by omega)
          else
            if h_10221897013757705681 : n ≤ 10221897013757705681 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07864 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07865 n (by omega) (by omega)
      else
        if h_10338154539722143333 : n ≤ 10338154539722143333 then
          if h_10279861437738481471 : n ≤ 10279861437738481471 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07866 n (by omega) (by omega)
          else
            if h_10308966719455711147 : n ≤ 10308966719455711147 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07867 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07868 n (by omega) (by omega)
        else
          if h_10367425028882972009 : n ≤ 10367425028882972009 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07869 n (by omega) (by omega)
          else
            if h_10396778200579565549 : n ≤ 10396778200579565549 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07870 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07871 n (by omega) (by omega)
    else
      if h_10604591206485625103 : n ≤ 10604591206485625103 then
        if h_10515024807358345303 : n ≤ 10515024807358345303 then
          if h_10455734340833714759 : n ≤ 10455734340833714759 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07872 n (by omega) (by omega)
          else
            if h_10485337740597059107 : n ≤ 10485337740597059107 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07873 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07874 n (by omega) (by omega)
        else
          if h_10544795912676961927 : n ≤ 10544795912676961927 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07875 n (by omega) (by omega)
          else
            if h_10574651430053000789 : n ≤ 10574651430053000789 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07876 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07877 n (by omega) (by omega)
      else
        if h_10694920465423961467 : n ≤ 10694920465423961467 then
          if h_10634615929353662887 : n ≤ 10634615929353662887 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07878 n (by omega) (by omega)
          else
            if h_10664725746308707253 : n ≤ 10664725746308707253 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07879 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07880 n (by omega) (by omega)
        else
          if h_10755567033568732871 : n ≤ 10755567033568732871 then
            if h_10725200836061863031 : n ≤ 10725200836061863031 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07881 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07882 n (by omega) (by omega)
          else
            if h_10786019233464957199 : n ≤ 10786019233464957199 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07883 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07884 n (by omega) (by omega)
