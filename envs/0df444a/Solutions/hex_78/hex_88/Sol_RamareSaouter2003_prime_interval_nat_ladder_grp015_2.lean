-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp015
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:46.938104+00:00
-- url     : https://prove2.me/submissions/ee04d2a5-fa38-4a6c-8b1f-7048e6651c33

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_1d.hex_d5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00701
import Theorems.hex_b8.hex_ff.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00702
import Theorems.hex_0f.hex_8a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00703
import Theorems.hex_9e.hex_09.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00704
import Theorems.hex_7b.hex_f8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00705
import Theorems.hex_e9.hex_8a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00706
import Theorems.hex_7d.hex_11.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00707
import Theorems.hex_b0.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00708
import Theorems.hex_92.hex_6a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00709
import Theorems.hex_3c.hex_f4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00710
import Theorems.hex_ef.hex_e5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00711
import Theorems.hex_2b.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00712
import Theorems.hex_dd.hex_81.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00713
import Theorems.hex_a1.hex_05.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00714
import Theorems.hex_87.hex_0c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00715
import Theorems.hex_43.hex_b4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00716
import Theorems.hex_a9.hex_25.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00717
import Theorems.hex_65.hex_07.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00718
import Theorems.hex_35.hex_69.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00719
import Theorems.hex_03.hex_2d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00720
import Theorems.hex_10.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00721
import Theorems.hex_82.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00722
import Theorems.hex_96.hex_52.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00723
import Theorems.hex_62.hex_54.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00724
import Theorems.hex_3f.hex_8f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00725
import Theorems.hex_bd.hex_6b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00726
import Theorems.hex_25.hex_d6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00727
import Theorems.hex_65.hex_86.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00728
import Theorems.hex_16.hex_5b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00729
import Theorems.hex_15.hex_fe.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00730
import Theorems.hex_f6.hex_3d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00731
import Theorems.hex_a8.hex_22.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00732
import Theorems.hex_6f.hex_38.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00733
import Theorems.hex_1e.hex_e8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00734
import Theorems.hex_70.hex_b1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00735
import Theorems.hex_37.hex_8c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00736
import Theorems.hex_b7.hex_c3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00737
import Theorems.hex_69.hex_1e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00738
import Theorems.hex_b3.hex_2d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00739
import Theorems.hex_94.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00740
import Theorems.hex_41.hex_24.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00741
import Theorems.hex_92.hex_46.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00742
import Theorems.hex_cc.hex_81.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00743
import Theorems.hex_1f.hex_dd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00744
import Theorems.hex_92.hex_41.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00745
import Theorems.hex_1e.hex_bf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00746
import Theorems.hex_82.hex_ce.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00747
import Theorems.hex_28.hex_f3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00748
import Theorems.hex_09.hex_83.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00749
import Theorems.hex_a3.hex_8d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00750

theorem solution (n : Nat)
    (hn : 50809618939 < n) (hupper : n <= 56954749447) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_53792528759 : n ≤ 53792528759 then
    if h_52219708417 : n ≤ 52219708417 then
      if h_51509729569 : n ≤ 51509729569 then
        if h_51158449541 : n ≤ 51158449541 then
          if h_50925624713 : n ≤ 50925624713 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00701 n (by omega) (by omega)
          else
            if h_51041901353 : n ≤ 51041901353 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00702 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00703 n (by omega) (by omega)
        else
          if h_51275269897 : n ≤ 51275269897 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00704 n (by omega) (by omega)
          else
            if h_51392362981 : n ≤ 51392362981 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00705 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00706 n (by omega) (by omega)
      else
        if h_51863476633 : n ≤ 51863476633 then
          if h_51627370283 : n ≤ 51627370283 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00707 n (by omega) (by omega)
          else
            if h_51745285747 : n ≤ 51745285747 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00708 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00709 n (by omega) (by omega)
        else
          if h_51981943597 : n ≤ 51981943597 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00710 n (by omega) (by omega)
          else
            if h_52100687297 : n ≤ 52100687297 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00711 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00712 n (by omega) (by omega)
    else
      if h_52939697407 : n ≤ 52939697407 then
        if h_52578442733 : n ≤ 52578442733 then
          if h_52339007569 : n ≤ 52339007569 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00713 n (by omega) (by omega)
          else
            if h_52458585457 : n ≤ 52458585457 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00714 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00715 n (by omega) (by omega)
        else
          if h_52698579943 : n ≤ 52698579943 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00716 n (by omega) (by omega)
          else
            if h_52818997991 : n ≤ 52818997991 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00717 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00718 n (by omega) (by omega)
      else
        if h_53303490703 : n ≤ 53303490703 then
          if h_53060678903 : n ≤ 53060678903 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00719 n (by omega) (by omega)
          else
            if h_53181943109 : n ≤ 53181943109 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00720 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00721 n (by omega) (by omega)
        else
          if h_53547438871 : n ≤ 53547438871 then
            if h_53425322417 : n ≤ 53425322417 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00722 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00723 n (by omega) (by omega)
          else
            if h_53669840773 : n ≤ 53669840773 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00724 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00725 n (by omega) (by omega)
  else
    if h_55287353581 : n ≤ 55287353581 then
      if h_54534703961 : n ≤ 54534703961 then
        if h_54162316519 : n ≤ 54162316519 then
          if h_53915503571 : n ≤ 53915503571 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00726 n (by omega) (by omega)
          else
            if h_54038765953 : n ≤ 54038765953 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00727 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00728 n (by omega) (by omega)
        else
          if h_54286155953 : n ≤ 54286155953 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00729 n (by omega) (by omega)
          else
            if h_54410284739 : n ≤ 54410284739 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00730 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00731 n (by omega) (by omega)
      else
        if h_54909710147 : n ≤ 54909710147 then
          if h_54659414137 : n ≤ 54659414137 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00732 n (by omega) (by omega)
          else
            if h_54784415977 : n ≤ 54784415977 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00733 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00734 n (by omega) (by omega)
        else
          if h_55035297269 : n ≤ 55035297269 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00735 n (by omega) (by omega)
          else
            if h_55161178217 : n ≤ 55161178217 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00736 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00737 n (by omega) (by omega)
    else
      if h_56050628423 : n ≤ 56050628423 then
        if h_55667653357 : n ≤ 55667653357 then
          if h_55413824111 : n ≤ 55413824111 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00738 n (by omega) (by omega)
          else
            if h_55540590461 : n ≤ 55540590461 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00739 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00740 n (by omega) (by omega)
        else
          if h_55795013429 : n ≤ 55795013429 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00741 n (by omega) (by omega)
          else
            if h_55922671583 : n ≤ 55922671583 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00742 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00743 n (by omega) (by omega)
      else
        if h_56436298153 : n ≤ 56436298153 then
          if h_56178884677 : n ≤ 56178884677 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00744 n (by omega) (by omega)
          else
            if h_56307440999 : n ≤ 56307440999 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00745 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00746 n (by omega) (by omega)
        else
          if h_56694917759 : n ≤ 56694917759 then
            if h_56565456763 : n ≤ 56565456763 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00747 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00748 n (by omega) (by omega)
          else
            if h_56824681783 : n ≤ 56824681783 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00749 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00750 n (by omega) (by omega)
