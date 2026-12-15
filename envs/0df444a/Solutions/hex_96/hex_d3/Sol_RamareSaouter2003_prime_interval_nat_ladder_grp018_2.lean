-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp018
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:46.119716+00:00
-- url     : https://prove2.me/submissions/c669c0a4-0c53-4d0e-9bab-9fa075c17b0d

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_c5.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00851
import Theorems.hex_1b.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00852
import Theorems.hex_5a.hex_3d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00853
import Theorems.hex_e9.hex_fc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00854
import Theorems.hex_0f.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00855
import Theorems.hex_97.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00856
import Theorems.hex_25.hex_5d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00857
import Theorems.hex_07.hex_0c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00858
import Theorems.hex_a6.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00859
import Theorems.hex_51.hex_f2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00860
import Theorems.hex_cb.hex_96.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00861
import Theorems.hex_e1.hex_68.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00862
import Theorems.hex_63.hex_d7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00863
import Theorems.hex_53.hex_c6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00864
import Theorems.hex_e8.hex_b4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00865
import Theorems.hex_b8.hex_5c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00866
import Theorems.hex_5c.hex_56.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00867
import Theorems.hex_fe.hex_0d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00868
import Theorems.hex_69.hex_3a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00869
import Theorems.hex_f2.hex_c9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00870
import Theorems.hex_3f.hex_05.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00871
import Theorems.hex_1d.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00872
import Theorems.hex_9c.hex_d0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00873
import Theorems.hex_92.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00874
import Theorems.hex_99.hex_9e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00875
import Theorems.hex_46.hex_28.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00876
import Theorems.hex_a3.hex_de.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00877
import Theorems.hex_74.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00878
import Theorems.hex_c1.hex_d1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00879
import Theorems.hex_aa.hex_dd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00880
import Theorems.hex_08.hex_c3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00881
import Theorems.hex_a7.hex_20.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00882
import Theorems.hex_04.hex_24.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00883
import Theorems.hex_d1.hex_24.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00884
import Theorems.hex_01.hex_07.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00885
import Theorems.hex_4e.hex_5b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00886
import Theorems.hex_ca.hex_a7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00887
import Theorems.hex_ed.hex_4b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00888
import Theorems.hex_3e.hex_a3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00889
import Theorems.hex_82.hex_56.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00890
import Theorems.hex_f5.hex_2b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00891
import Theorems.hex_ce.hex_3e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00892
import Theorems.hex_c1.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00893
import Theorems.hex_45.hex_c7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00894
import Theorems.hex_c9.hex_08.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00895
import Theorems.hex_67.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00896
import Theorems.hex_5e.hex_3e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00897
import Theorems.hex_0c.hex_00.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00898
import Theorems.hex_f8.hex_07.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00899
import Theorems.hex_39.hex_a0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00900

theorem solution (n : Nat)
    (hn : 71627919427 < n) (hupper : n <= 80362118567) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_75866622691 : n ≤ 75866622691 then
    if h_73631416967 : n ≤ 73631416967 then
      if h_72622604653 : n ≤ 72622604653 then
        if h_72123508819 : n ≤ 72123508819 then
          if h_71792727869 : n ≤ 71792727869 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00851 n (by omega) (by omega)
          else
            if h_71957923979 : n ≤ 71957923979 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00852 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00853 n (by omega) (by omega)
        else
          if h_72289483243 : n ≤ 72289483243 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00854 n (by omega) (by omega)
          else
            if h_72455848217 : n ≤ 72455848217 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00855 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00856 n (by omega) (by omega)
      else
        if h_73125232123 : n ≤ 73125232123 then
          if h_72789753461 : n ≤ 72789753461 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00857 n (by omega) (by omega)
          else
            if h_72957295627 : n ≤ 72957295627 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00858 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00859 n (by omega) (by omega)
        else
          if h_73293563881 : n ≤ 73293563881 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00860 n (by omega) (by omega)
          else
            if h_73462291849 : n ≤ 73462291849 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00861 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00862 n (by omega) (by omega)
    else
      if h_74654561747 : n ≤ 74654561747 then
        if h_74141184899 : n ≤ 74141184899 then
          if h_73800940217 : n ≤ 73800940217 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00863 n (by omega) (by omega)
          else
            if h_73970862527 : n ≤ 73970862527 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00864 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00865 n (by omega) (by omega)
        else
          if h_74311908193 : n ≤ 74311908193 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00866 n (by omega) (by omega)
          else
            if h_74483033501 : n ≤ 74483033501 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00867 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00868 n (by omega) (by omega)
      else
        if h_75171573703 : n ≤ 75171573703 then
          if h_74826493879 : n ≤ 74826493879 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00869 n (by omega) (by omega)
          else
            if h_74998830869 : n ≤ 74998830869 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00870 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00871 n (by omega) (by omega)
        else
          if h_75518280731 : n ≤ 75518280731 then
            if h_75344723347 : n ≤ 75344723347 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00872 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00873 n (by omega) (by omega)
          else
            if h_75692246827 : n ≤ 75692246827 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00874 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00875 n (by omega) (by omega)
  else
    if h_77991456343 : n ≤ 77991456343 then
      if h_76921538581 : n ≤ 76921538581 then
        if h_76392218921 : n ≤ 76392218921 then
          if h_76041409393 : n ≤ 76041409393 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00876 n (by omega) (by omega)
          else
            if h_76216607767 : n ≤ 76216607767 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00877 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00878 n (by omega) (by omega)
        else
          if h_76568243711 : n ≤ 76568243711 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00879 n (by omega) (by omega)
          else
            if h_76744683293 : n ≤ 76744683293 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00880 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00881 n (by omega) (by omega)
      else
        if h_77454608713 : n ≤ 77454608713 then
          if h_77098810583 : n ≤ 77098810583 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00882 n (by omega) (by omega)
          else
            if h_77276500291 : n ≤ 77276500291 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00883 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00884 n (by omega) (by omega)
        else
          if h_77633136859 : n ≤ 77633136859 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00885 n (by omega) (by omega)
          else
            if h_77812085731 : n ≤ 77812085731 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00886 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00887 n (by omega) (by omega)
    else
      if h_79076593571 : n ≤ 79076593571 then
        if h_78532108679 : n ≤ 78532108679 then
          if h_78171249703 : n ≤ 78171249703 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00888 n (by omega) (by omega)
          else
            if h_78351466729 : n ≤ 78351466729 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00889 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00890 n (by omega) (by omega)
        else
          if h_78713176417 : n ≤ 78713176417 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00891 n (by omega) (by omega)
          else
            if h_78894671041 : n ≤ 78894671041 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00892 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00893 n (by omega) (by omega)
      else
        if h_79624938641 : n ≤ 79624938641 then
          if h_79258944953 : n ≤ 79258944953 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00894 n (by omega) (by omega)
          else
            if h_79441726303 : n ≤ 79441726303 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00895 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00896 n (by omega) (by omega)
        else
          if h_79992660403 : n ≤ 79992660403 then
            if h_79808582983 : n ≤ 79808582983 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00897 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00898 n (by omega) (by omega)
          else
            if h_80177171911 : n ≤ 80177171911 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00899 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00900 n (by omega) (by omega)
