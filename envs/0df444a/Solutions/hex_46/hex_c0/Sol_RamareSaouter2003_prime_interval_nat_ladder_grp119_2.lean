-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp119
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:34.66853+00:00
-- url     : https://prove2.me/submissions/d45c7264-5656-4ee8-b379-7af3c15aa7b3

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_17.hex_a2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05901
import Theorems.hex_12.hex_83.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05902
import Theorems.hex_8a.hex_51.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05903
import Theorems.hex_01.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05904
import Theorems.hex_d6.hex_34.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05905
import Theorems.hex_74.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05906
import Theorems.hex_f9.hex_1d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05907
import Theorems.hex_d0.hex_15.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05908
import Theorems.hex_58.hex_3d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05909
import Theorems.hex_05.hex_d0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05910
import Theorems.hex_85.hex_5e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05911
import Theorems.hex_ac.hex_70.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05912
import Theorems.hex_bb.hex_07.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05913
import Theorems.hex_7c.hex_49.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05914
import Theorems.hex_9a.hex_b0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05915
import Theorems.hex_b5.hex_34.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05916
import Theorems.hex_8d.hex_4d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05917
import Theorems.hex_88.hex_aa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05918
import Theorems.hex_22.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05919
import Theorems.hex_49.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05920
import Theorems.hex_e1.hex_4e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05921
import Theorems.hex_c5.hex_01.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05922
import Theorems.hex_81.hex_c9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05923
import Theorems.hex_69.hex_3a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05924
import Theorems.hex_45.hex_2f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05925
import Theorems.hex_3d.hex_38.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05926
import Theorems.hex_93.hex_c5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05927
import Theorems.hex_40.hex_9e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05928
import Theorems.hex_f9.hex_83.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05929
import Theorems.hex_bc.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05930
import Theorems.hex_d5.hex_2b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05931
import Theorems.hex_a0.hex_1d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05932
import Theorems.hex_79.hex_ca.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05933
import Theorems.hex_31.hex_e9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05934
import Theorems.hex_4e.hex_88.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05935
import Theorems.hex_46.hex_82.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05936
import Theorems.hex_9f.hex_ef.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05937
import Theorems.hex_03.hex_fc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05938
import Theorems.hex_8e.hex_c6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05939
import Theorems.hex_1d.hex_1e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05940
import Theorems.hex_3b.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05941
import Theorems.hex_3d.hex_a2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05942
import Theorems.hex_df.hex_8d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05943
import Theorems.hex_4d.hex_88.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05944
import Theorems.hex_5d.hex_95.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05945
import Theorems.hex_5f.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05946
import Theorems.hex_33.hex_25.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05947
import Theorems.hex_66.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05948
import Theorems.hex_53.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05949
import Theorems.hex_06.hex_d4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05950

theorem solution (n : Nat)
    (hn : 39629926580993773 < n) (hupper : n <= 45647159062049219) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_42532249398506473 : n ≤ 42532249398506473 then
    if h_40997431269123001 : n ≤ 40997431269123001 then
      if h_40307864671258577 : n ≤ 40307864671258577 then
        if h_39967473223968013 : n ≤ 39967473223968013 then
          if h_39742124405266837 : n ≤ 39742124405266837 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05901 n (by omega) (by omega)
          else
            if h_39854638118600089 : n ≤ 39854638118600089 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05902 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05903 n (by omega) (by omega)
        else
          if h_40080599138294581 : n ≤ 40080599138294581 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05904 n (by omega) (by omega)
          else
            if h_40194066994132309 : n ≤ 40194066994132309 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05905 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05906 n (by omega) (by omega)
      else
        if h_40651190268026941 : n ≤ 40651190268026941 then
          if h_40421987678246693 : n ≤ 40421987678246693 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05907 n (by omega) (by omega)
          else
            if h_40536422607854609 : n ≤ 40536422607854609 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05908 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05909 n (by omega) (by omega)
        else
          if h_40766265130828609 : n ≤ 40766265130828609 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05910 n (by omega) (by omega)
          else
            if h_40881682998214087 : n ≤ 40881682998214087 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05911 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05912 n (by omega) (by omega)
    else
      if h_41698812515294401 : n ≤ 41698812515294401 then
        if h_41346643632576467 : n ≤ 41346643632576467 then
          if h_41113507009271479 : n ≤ 41113507009271479 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05913 n (by omega) (by omega)
          else
            if h_41229911704916639 : n ≤ 41229911704916639 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05914 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05915 n (by omega) (by omega)
        else
          if h_41463700617244601 : n ≤ 41463700617244601 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05916 n (by omega) (by omega)
          else
            if h_41581084558773059 : n ≤ 41581084558773059 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05917 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05918 n (by omega) (by omega)
      else
        if h_42053960777744219 : n ≤ 42053960777744219 then
          if h_41816848367986451 : n ≤ 41816848367986451 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05919 n (by omega) (by omega)
          else
            if h_41935239492774601 : n ≤ 41935239492774601 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05920 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05921 n (by omega) (by omega)
        else
          if h_42292427912770331 : n ≤ 42292427912770331 then
            if h_42173026487355103 : n ≤ 42173026487355103 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05922 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05923 n (by omega) (by omega)
          else
            if h_42412170701904799 : n ≤ 42412170701904799 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05924 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05925 n (by omega) (by omega)
  else
    if h_43999954133471227 : n ≤ 43999954133471227 then
      if h_43259880251026937 : n ≤ 43259880251026937 then
        if h_42894517970346137 : n ≤ 42894517970346137 then
          if h_42652659347550433 : n ≤ 42652659347550433 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05926 n (by omega) (by omega)
          else
            if h_42773418189767519 : n ≤ 42773418189767519 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05927 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05928 n (by omega) (by omega)
        else
          if h_43015959440146577 : n ≤ 43015959440146577 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05929 n (by omega) (by omega)
          else
            if h_43137747445324927 : n ≤ 43137747445324927 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05930 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05931 n (by omega) (by omega)
      else
        if h_43628336339888851 : n ≤ 43628336339888851 then
          if h_43382352298888717 : n ≤ 43382352298888717 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05932 n (by omega) (by omega)
          else
            if h_43505178153505331 : n ≤ 43505178153505331 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05933 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05934 n (by omega) (by omega)
        else
          if h_43751854360265549 : n ≤ 43751854360265549 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05935 n (by omega) (by omega)
          else
            if h_43875728802459767 : n ≤ 43875728802459767 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05936 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05937 n (by omega) (by omega)
    else
      if h_44752693416525599 : n ≤ 44752693416525599 then
        if h_44374723559512391 : n ≤ 44374723559512391 then
          if h_44124523531080407 : n ≤ 44124523531080407 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05938 n (by omega) (by omega)
          else
            if h_44249440657272041 : n ≤ 44249440657272041 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05939 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05940 n (by omega) (by omega)
        else
          if h_44500356104466253 : n ≤ 44500356104466253 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05941 n (by omega) (by omega)
          else
            if h_44626348758324649 : n ≤ 44626348758324649 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05942 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05943 n (by omega) (by omega)
      else
        if h_45133866286588867 : n ≤ 45133866286588867 then
          if h_44879392484933549 : n ≤ 44879392484933549 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05944 n (by omega) (by omega)
          else
            if h_45006442096294619 : n ≤ 45006442096294619 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05945 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05946 n (by omega) (by omega)
        else
          if h_45389789419889077 : n ≤ 45389789419889077 then
            if h_45261644241289841 : n ≤ 45261644241289841 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05947 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05948 n (by omega) (by omega)
          else
            if h_45518296254706841 : n ≤ 45518296254706841 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05949 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05950 n (by omega) (by omega)
