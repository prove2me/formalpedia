-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp094
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:12:54.938123+00:00
-- url     : https://prove2.me/submissions/0f257bce-61a0-4981-ad74-f09c1889fad5

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_92.hex_41.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04651
import Theorems.hex_7c.hex_4e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04652
import Theorems.hex_f5.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04653
import Theorems.hex_19.hex_d2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04654
import Theorems.hex_2e.hex_5b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04655
import Theorems.hex_fe.hex_cc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04656
import Theorems.hex_a5.hex_06.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04657
import Theorems.hex_14.hex_6a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04658
import Theorems.hex_f4.hex_c9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04659
import Theorems.hex_34.hex_13.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04660
import Theorems.hex_bd.hex_1c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04661
import Theorems.hex_5f.hex_a2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04662
import Theorems.hex_f3.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04663
import Theorems.hex_36.hex_d4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04664
import Theorems.hex_70.hex_62.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04665
import Theorems.hex_4d.hex_e9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04666
import Theorems.hex_80.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04667
import Theorems.hex_bc.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04668
import Theorems.hex_c8.hex_81.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04669
import Theorems.hex_6a.hex_f2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04670
import Theorems.hex_47.hex_35.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04671
import Theorems.hex_71.hex_6b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04672
import Theorems.hex_fd.hex_03.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04673
import Theorems.hex_22.hex_a5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04674
import Theorems.hex_85.hex_61.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04675
import Theorems.hex_c1.hex_2a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04676
import Theorems.hex_37.hex_3d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04677
import Theorems.hex_f3.hex_a5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04678
import Theorems.hex_ca.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04679
import Theorems.hex_db.hex_6c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04680
import Theorems.hex_a4.hex_3d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04681
import Theorems.hex_98.hex_8e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04682
import Theorems.hex_60.hex_5c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04683
import Theorems.hex_e6.hex_38.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04684
import Theorems.hex_cc.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04685
import Theorems.hex_3e.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04686
import Theorems.hex_40.hex_52.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04687
import Theorems.hex_dc.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04688
import Theorems.hex_68.hex_81.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04689
import Theorems.hex_11.hex_b0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04690
import Theorems.hex_4f.hex_c3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04691
import Theorems.hex_55.hex_cb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04692
import Theorems.hex_27.hex_5b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04693
import Theorems.hex_aa.hex_5d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04694
import Theorems.hex_2a.hex_cd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04695
import Theorems.hex_d2.hex_20.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04696
import Theorems.hex_65.hex_86.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04697
import Theorems.hex_f6.hex_8b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04698
import Theorems.hex_12.hex_a9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04699
import Theorems.hex_58.hex_3b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04700

theorem solution (n : Nat)
    (hn : 1157209303635617 < n) (hupper : n <= 1332869397939077) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_1241940703469813 : n ≤ 1241940703469813 then
    if h_1197134337814763 : n ≤ 1197134337814763 then
      if h_1177004638634731 : n ≤ 1177004638634731 then
        if h_1167065489377979 : n ≤ 1167065489377979 then
          if h_1160485216693091 : n ≤ 1160485216693091 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04651 n (by omega) (by omega)
          else
            if h_1163770742852141 : n ≤ 1163770742852141 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04652 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04653 n (by omega) (by omega)
        else
          if h_1170369272146049 : n ≤ 1170369272146049 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04654 n (by omega) (by omega)
          else
            if h_1173682316191361 : n ≤ 1173682316191361 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04655 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04656 n (by omega) (by omega)
      else
        if h_1187028653760953 : n ≤ 1187028653760953 then
          if h_1180336123380959 : n ≤ 1180336123380959 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04657 n (by omega) (by omega)
          else
            if h_1183677406740187 : n ≤ 1183677406740187 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04658 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04659 n (by omega) (by omega)
        else
          if h_1190389465919389 : n ≤ 1190389465919389 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04660 n (by omega) (by omega)
          else
            if h_1193756409357839 : n ≤ 1193756409357839 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04661 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04662 n (by omega) (by omega)
    else
      if h_1217609459740801 : n ≤ 1217609459740801 then
        if h_1207328653661149 : n ≤ 1207328653661149 then
          if h_1200523484006251 : n ≤ 1200523484006251 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04663 n (by omega) (by omega)
          else
            if h_1203921373892669 : n ≤ 1203921373892669 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04664 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04665 n (by omega) (by omega)
        else
          if h_1210745549396897 : n ≤ 1210745549396897 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04666 n (by omega) (by omega)
          else
            if h_1214172083114513 : n ≤ 1214172083114513 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04667 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04668 n (by omega) (by omega)
      else
        if h_1227979617856279 : n ≤ 1227979617856279 then
          if h_1221056378281951 : n ≤ 1221056378281951 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04669 n (by omega) (by omega)
          else
            if h_1224512783861651 : n ≤ 1224512783861651 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04670 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04671 n (by omega) (by omega)
        else
          if h_1234939999107407 : n ≤ 1234939999107407 then
            if h_1231455278366147 : n ≤ 1231455278366147 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04672 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04673 n (by omega) (by omega)
          else
            if h_1238435202910627 : n ≤ 1238435202910627 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04674 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04675 n (by omega) (by omega)
  else
    if h_1284781008832913 : n ≤ 1284781008832913 then
      if h_1263178107892307 : n ≤ 1263178107892307 then
        if h_1252513255471493 : n ≤ 1252513255471493 then
          if h_1245455674591451 : n ≤ 1245455674591451 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04676 n (by omega) (by omega)
          else
            if h_1248981480309083 : n ≤ 1248981480309083 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04677 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04678 n (by omega) (by omega)
        else
          if h_1256058035166523 : n ≤ 1256058035166523 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04679 n (by omega) (by omega)
          else
            if h_1259612149323169 : n ≤ 1259612149323169 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04680 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04681 n (by omega) (by omega)
      else
        if h_1273933213563121 : n ≤ 1273933213563121 then
          if h_1266752952385247 : n ≤ 1266752952385247 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04682 n (by omega) (by omega)
          else
            if h_1270337838484853 : n ≤ 1270337838484853 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04683 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04684 n (by omega) (by omega)
        else
          if h_1277539603392781 : n ≤ 1277539603392781 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04685 n (by omega) (by omega)
          else
            if h_1281154455288217 : n ≤ 1281154455288217 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04686 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04687 n (by omega) (by omega)
    else
      if h_1306758151578409 : n ≤ 1306758151578409 then
        if h_1295722309562497 : n ≤ 1295722309562497 then
          if h_1288416637032131 : n ≤ 1288416637032131 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04688 n (by omega) (by omega)
          else
            if h_1292064377094847 : n ≤ 1292064377094847 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04689 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04690 n (by omega) (by omega)
        else
          if h_1299390750647177 : n ≤ 1299390750647177 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04691 n (by omega) (by omega)
          else
            if h_1303068779037661 : n ≤ 1303068779037661 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04692 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04693 n (by omega) (by omega)
      else
        if h_1317886169203421 : n ≤ 1317886169203421 then
          if h_1310457155181371 : n ≤ 1310457155181371 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04694 n (by omega) (by omega)
          else
            if h_1314166101037483 : n ≤ 1314166101037483 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04695 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04696 n (by omega) (by omega)
        else
          if h_1325356419741619 : n ≤ 1325356419741619 then
            if h_1321617384088879 : n ≤ 1321617384088879 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04697 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04698 n (by omega) (by omega)
          else
            if h_1329108760412747 : n ≤ 1329108760412747 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04699 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04700 n (by omega) (by omega)
