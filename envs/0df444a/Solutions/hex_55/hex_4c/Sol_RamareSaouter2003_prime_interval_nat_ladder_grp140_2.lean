-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp140
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:20.178438+00:00
-- url     : https://prove2.me/submissions/f88f168f-5117-4e14-8729-443cca45159e

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_a1.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06951
import Theorems.hex_c0.hex_8d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06952
import Theorems.hex_41.hex_b0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06953
import Theorems.hex_5a.hex_4f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06954
import Theorems.hex_96.hex_a1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06955
import Theorems.hex_6b.hex_0f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06956
import Theorems.hex_1a.hex_b5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06957
import Theorems.hex_79.hex_36.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06958
import Theorems.hex_22.hex_42.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06959
import Theorems.hex_95.hex_d8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06960
import Theorems.hex_47.hex_5d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06961
import Theorems.hex_ef.hex_0c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06962
import Theorems.hex_dc.hex_49.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06963
import Theorems.hex_01.hex_f0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06964
import Theorems.hex_37.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06965
import Theorems.hex_ce.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06966
import Theorems.hex_b4.hex_cb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06967
import Theorems.hex_67.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06968
import Theorems.hex_f3.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06969
import Theorems.hex_d0.hex_e7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06970
import Theorems.hex_ff.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06971
import Theorems.hex_2f.hex_eb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06972
import Theorems.hex_58.hex_36.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06973
import Theorems.hex_cc.hex_58.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06974
import Theorems.hex_25.hex_20.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06975
import Theorems.hex_a5.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06976
import Theorems.hex_14.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06977
import Theorems.hex_84.hex_be.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06978
import Theorems.hex_ba.hex_84.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06979
import Theorems.hex_32.hex_7c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06980
import Theorems.hex_1f.hex_81.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06981
import Theorems.hex_3c.hex_b1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06982
import Theorems.hex_78.hex_30.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06983
import Theorems.hex_78.hex_09.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06984
import Theorems.hex_df.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06985
import Theorems.hex_da.hex_66.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06986
import Theorems.hex_b5.hex_87.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06987
import Theorems.hex_2a.hex_4e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06988
import Theorems.hex_fd.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06989
import Theorems.hex_47.hex_95.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06990
import Theorems.hex_c7.hex_42.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06991
import Theorems.hex_59.hex_b7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06992
import Theorems.hex_de.hex_39.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06993
import Theorems.hex_a1.hex_9d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06994
import Theorems.hex_88.hex_ed.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06995
import Theorems.hex_88.hex_6a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06996
import Theorems.hex_c9.hex_f1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06997
import Theorems.hex_7c.hex_c4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06998
import Theorems.hex_1e.hex_c9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06999
import Theorems.hex_7d.hex_f2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07000

theorem solution (n : Nat)
    (hn : 771356764495307657 < n) (hupper : n <= 888481536827254001) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_827850458304847387 : n ≤ 827850458304847387 then
    if h_797975704979330819 : n ≤ 797975704979330819 then
      if h_784553386383421637 : n ≤ 784553386383421637 then
        if h_777927075185066363 : n ≤ 777927075185066363 then
          if h_773540696144587967 : n ≤ 773540696144587967 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06951 n (by omega) (by omega)
          else
            if h_775730820648028367 : n ≤ 775730820648028367 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06952 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06953 n (by omega) (by omega)
        else
          if h_780129622990672091 : n ≤ 780129622990672091 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06954 n (by omega) (by omega)
          else
            if h_782338390846855889 : n ≤ 782338390846855889 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06955 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06956 n (by omega) (by omega)
      else
        if h_791236026852631939 : n ≤ 791236026852631939 then
          if h_786774685182906509 : n ≤ 786774685182906509 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06957 n (by omega) (by omega)
          else
            if h_789002152899294617 : n ≤ 789002152899294617 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06958 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06959 n (by omega) (by omega)
        else
          if h_793476247554528253 : n ≤ 793476247554528253 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06960 n (by omega) (by omega)
          else
            if h_795722778684896341 : n ≤ 795722778684896341 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06961 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06962 n (by omega) (by omega)
    else
      if h_811627694640542051 : n ≤ 811627694640542051 then
        if h_804772682927284307 : n ≤ 804772682927284307 then
          if h_800234922021252433 : n ≤ 800234922021252433 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06963 n (by omega) (by omega)
          else
            if h_802500611369829557 : n ≤ 802500611369829557 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06964 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06965 n (by omega) (by omega)
        else
          if h_807051230946931963 : n ≤ 807051230946931963 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06966 n (by omega) (by omega)
          else
            if h_809336235107741291 : n ≤ 809336235107741291 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06967 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06968 n (by omega) (by omega)
      else
        if h_818541029539832671 : n ≤ 818541029539832671 then
          if h_813925574554394573 : n ≤ 813925574554394573 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06969 n (by omega) (by omega)
          else
            if h_816230047381463669 : n ≤ 816230047381463669 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06970 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06971 n (by omega) (by omega)
        else
          if h_823182587832475669 : n ≤ 823182587832475669 then
            if h_820858567453233047 : n ≤ 820858567453233047 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06972 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06973 n (by omega) (by omega)
          else
            if h_825513255284328383 : n ≤ 825513255284328383 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06974 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06975 n (by omega) (by omega)
  else
    if h_856418846823705527 : n ≤ 856418846823705527 then
      if h_842013507434042591 : n ≤ 842013507434042591 then
        if h_834901932405527923 : n ≤ 834901932405527923 then
          if h_830194323787427861 : n ≤ 830194323787427861 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06976 n (by omega) (by omega)
          else
            if h_832544769025234673 : n ≤ 832544769025234673 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06977 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06978 n (by omega) (by omega)
        else
          if h_837265789765791733 : n ≤ 837265789765791733 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06979 n (by omega) (by omega)
          else
            if h_839636267243907479 : n ≤ 839636267243907479 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06980 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06981 n (by omega) (by omega)
      else
        if h_849185616454382443 : n ≤ 849185616454382443 then
          if h_844397452996003339 : n ≤ 844397452996003339 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06982 n (by omega) (by omega)
          else
            if h_846788162186529323 : n ≤ 846788162186529323 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06983 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06984 n (by omega) (by omega)
        else
          if h_851589907384913371 : n ≤ 851589907384913371 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06985 n (by omega) (by omega)
          else
            if h_854000947978799287 : n ≤ 854000947978799287 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06986 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06987 n (by omega) (by omega)
    else
      if h_871070663868652223 : n ≤ 871070663868652223 then
        if h_863713694404767643 : n ≤ 863713694404767643 then
          if h_858843568502901659 : n ≤ 858843568502901659 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06988 n (by omega) (by omega)
          else
            if h_861275166502460429 : n ≤ 861275166502460429 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06989 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06990 n (by omega) (by omega)
        else
          if h_866159129750495873 : n ≤ 866159129750495873 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06991 n (by omega) (by omega)
          else
            if h_868611489081889559 : n ≤ 868611489081889559 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06992 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06993 n (by omega) (by omega)
      else
        if h_878490207440326783 : n ≤ 878490207440326783 then
          if h_873536892753426047 : n ≤ 873536892753426047 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06994 n (by omega) (by omega)
          else
            if h_876010005367519513 : n ≤ 876010005367519513 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06995 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06996 n (by omega) (by omega)
        else
          if h_883471760574018337 : n ≤ 883471760574018337 then
            if h_880977446784596879 : n ≤ 880977446784596879 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06997 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06998 n (by omega) (by omega)
          else
            if h_885973102086575849 : n ≤ 885973102086575849 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06999 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07000 n (by omega) (by omega)
