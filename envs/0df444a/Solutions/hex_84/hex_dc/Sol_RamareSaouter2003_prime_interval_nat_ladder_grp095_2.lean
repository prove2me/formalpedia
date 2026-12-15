-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp095
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:12:54.927358+00:00
-- url     : https://prove2.me/submissions/dd2de9e7-8ea3-4e44-82b6-85ca825ab7bd

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_6b.hex_c3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04701
import Theorems.hex_34.hex_1c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04702
import Theorems.hex_fe.hex_87.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04703
import Theorems.hex_7a.hex_5e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04704
import Theorems.hex_6d.hex_05.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04705
import Theorems.hex_0b.hex_0e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04706
import Theorems.hex_9e.hex_0b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04707
import Theorems.hex_2a.hex_2e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04708
import Theorems.hex_46.hex_01.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04709
import Theorems.hex_98.hex_e5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04710
import Theorems.hex_65.hex_ca.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04711
import Theorems.hex_17.hex_54.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04712
import Theorems.hex_6a.hex_12.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04713
import Theorems.hex_9f.hex_c4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04714
import Theorems.hex_38.hex_1a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04715
import Theorems.hex_bc.hex_02.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04716
import Theorems.hex_e1.hex_63.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04717
import Theorems.hex_00.hex_1e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04718
import Theorems.hex_14.hex_97.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04719
import Theorems.hex_0a.hex_8a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04720
import Theorems.hex_27.hex_09.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04721
import Theorems.hex_4a.hex_34.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04722
import Theorems.hex_aa.hex_d0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04723
import Theorems.hex_6b.hex_b2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04724
import Theorems.hex_42.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04725
import Theorems.hex_49.hex_7e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04726
import Theorems.hex_0d.hex_1f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04727
import Theorems.hex_4b.hex_bb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04728
import Theorems.hex_6d.hex_3a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04729
import Theorems.hex_46.hex_ca.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04730
import Theorems.hex_68.hex_2c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04731
import Theorems.hex_73.hex_8e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04732
import Theorems.hex_b3.hex_b1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04733
import Theorems.hex_04.hex_4e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04734
import Theorems.hex_3b.hex_3e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04735
import Theorems.hex_ad.hex_00.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04736
import Theorems.hex_d5.hex_8c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04737
import Theorems.hex_4d.hex_4c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04738
import Theorems.hex_33.hex_fd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04739
import Theorems.hex_3f.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04740
import Theorems.hex_bf.hex_08.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04741
import Theorems.hex_d8.hex_38.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04742
import Theorems.hex_f4.hex_c4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04743
import Theorems.hex_b9.hex_ac.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04744
import Theorems.hex_fa.hex_2e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04745
import Theorems.hex_50.hex_65.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04746
import Theorems.hex_d1.hex_c5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04747
import Theorems.hex_c4.hex_97.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04748
import Theorems.hex_41.hex_4d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04749
import Theorems.hex_a7.hex_9e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04750

theorem solution (n : Nat)
    (hn : 1332869397939077 < n) (hupper : n <= 1535198451695543) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_1430466675481579 : n ≤ 1430466675481579 then
    if h_1378860271718467 : n ≤ 1378860271718467 then
      if h_1355670489342349 : n ≤ 1355670489342349 then
        if h_1344221684057267 : n ≤ 1344221684057267 then
          if h_1336642295243923 : n ≤ 1336642295243923 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04701 n (by omega) (by omega)
          else
            if h_1340426528863529 : n ≤ 1340426528863529 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04702 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04703 n (by omega) (by omega)
        else
          if h_1348027345619263 : n ≤ 1348027345619263 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04704 n (by omega) (by omega)
          else
            if h_1351843828076767 : n ≤ 1351843828076767 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04705 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04706 n (by omega) (by omega)
      else
        if h_1367215025426741 : n ≤ 1367215025426741 then
          if h_1359508756750273 : n ≤ 1359508756750273 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04707 n (by omega) (by omega)
          else
            if h_1363356435001823 : n ≤ 1363356435001823 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04708 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04709 n (by omega) (by omega)
        else
          if h_1371085437664651 : n ≤ 1371085437664651 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04710 n (by omega) (by omega)
          else
            if h_1374967400946047 : n ≤ 1374967400946047 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04711 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04712 n (by omega) (by omega)
    else
      if h_1402439344758953 : n ≤ 1402439344758953 then
        if h_1390598605356661 : n ≤ 1390598605356661 then
          if h_1382763555068317 : n ≤ 1382763555068317 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04713 n (by omega) (by omega)
          else
            if h_1386675258815141 : n ≤ 1386675258815141 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04714 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04715 n (by omega) (by omega)
        else
          if h_1394535709738937 : n ≤ 1394535709738937 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04716 n (by omega) (by omega)
          else
            if h_1398482864674949 : n ≤ 1398482864674949 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04717 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04718 n (by omega) (by omega)
      else
        if h_1414384587767051 : n ≤ 1414384587767051 then
          if h_1406409888906577 : n ≤ 1406409888906577 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04719 n (by omega) (by omega)
          else
            if h_1410391829661313 : n ≤ 1410391829661313 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04720 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04721 n (by omega) (by omega)
        else
          if h_1422403479354581 : n ≤ 1422403479354581 then
            if h_1418388639637759 : n ≤ 1418388639637759 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04722 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04723 n (by omega) (by omega)
          else
            if h_1426430040535673 : n ≤ 1426430040535673 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04724 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04725 n (by omega) (by omega)
  else
    if h_1479817157466407 : n ≤ 1479817157466407 then
      if h_1454931222502621 : n ≤ 1454931222502621 then
        if h_1442648940110401 : n ≤ 1442648940110401 then
          if h_1434516666040037 : n ≤ 1434516666040037 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04726 n (by omega) (by omega)
          else
            if h_1438577538194971 : n ≤ 1438577538194971 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04727 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04728 n (by omega) (by omega)
        else
          if h_1446732482069311 : n ≤ 1446732482069311 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04729 n (by omega) (by omega)
          else
            if h_1450828349142691 : n ≤ 1450828349142691 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04730 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04731 n (by omega) (by omega)
      else
        if h_1467322723128883 : n ≤ 1467322723128883 then
          if h_1459049978142677 : n ≤ 1459049978142677 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04732 n (by omega) (by omega)
          else
            if h_1463180596748341 : n ≤ 1463180596748341 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04733 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04734 n (by omega) (by omega)
        else
          if h_1471477148963357 : n ≤ 1471477148963357 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04735 n (by omega) (by omega)
          else
            if h_1475641825704433 : n ≤ 1475641825704433 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04736 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04737 n (by omega) (by omega)
    else
      if h_1505126016677573 : n ≤ 1505126016677573 then
        if h_1492418031724031 : n ≤ 1492418031724031 then
          if h_1484004320944487 : n ≤ 1484004320944487 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04738 n (by omega) (by omega)
          else
            if h_1488205115395753 : n ≤ 1488205115395753 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04739 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04740 n (by omega) (by omega)
        else
          if h_1496642314108993 : n ≤ 1496642314108993 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04741 n (by omega) (by omega)
          else
            if h_1500878067184877 : n ≤ 1500878067184877 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04742 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04743 n (by omega) (by omega)
      else
        if h_1517939544424103 : n ≤ 1517939544424103 then
          if h_1509387430400621 : n ≤ 1509387430400621 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04744 n (by omega) (by omega)
          else
            if h_1513653925722121 : n ≤ 1513653925722121 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04745 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04746 n (by omega) (by omega)
        else
          if h_1526545276418761 : n ≤ 1526545276418761 then
            if h_1522236833520181 : n ≤ 1522236833520181 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04747 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04748 n (by omega) (by omega)
          else
            if h_1530866695036253 : n ≤ 1530866695036253 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04749 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04750 n (by omega) (by omega)
