-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp036
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:25.249778+00:00
-- url     : https://prove2.me/submissions/1b9364e7-98f8-4009-9d89-25e903dca400

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_18.hex_f1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01751
import Theorems.hex_46.hex_df.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01752
import Theorems.hex_a6.hex_b1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01753
import Theorems.hex_ca.hex_1e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01754
import Theorems.hex_17.hex_39.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01755
import Theorems.hex_bb.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01756
import Theorems.hex_5e.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01757
import Theorems.hex_2a.hex_41.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01758
import Theorems.hex_1b.hex_59.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01759
import Theorems.hex_62.hex_f0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01760
import Theorems.hex_02.hex_ef.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01761
import Theorems.hex_d3.hex_f9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01762
import Theorems.hex_4c.hex_3d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01763
import Theorems.hex_14.hex_1b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01764
import Theorems.hex_6d.hex_36.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01765
import Theorems.hex_2c.hex_87.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01766
import Theorems.hex_c6.hex_61.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01767
import Theorems.hex_65.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01768
import Theorems.hex_5b.hex_49.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01769
import Theorems.hex_0e.hex_8b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01770
import Theorems.hex_7e.hex_72.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01771
import Theorems.hex_a5.hex_3b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01772
import Theorems.hex_56.hex_81.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01773
import Theorems.hex_9d.hex_9a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01774
import Theorems.hex_8d.hex_e8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01775
import Theorems.hex_e4.hex_af.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01776
import Theorems.hex_24.hex_20.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01777
import Theorems.hex_e6.hex_93.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01778
import Theorems.hex_37.hex_28.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01779
import Theorems.hex_44.hex_89.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01780
import Theorems.hex_45.hex_a2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01781
import Theorems.hex_29.hex_f3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01782
import Theorems.hex_42.hex_04.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01783
import Theorems.hex_40.hex_37.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01784
import Theorems.hex_3e.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01785
import Theorems.hex_ad.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01786
import Theorems.hex_6a.hex_f2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01787
import Theorems.hex_f6.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01788
import Theorems.hex_9b.hex_b7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01789
import Theorems.hex_50.hex_c5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01790
import Theorems.hex_7a.hex_ea.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01791
import Theorems.hex_15.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01792
import Theorems.hex_9b.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01793
import Theorems.hex_06.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01794
import Theorems.hex_ea.hex_c9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01795
import Theorems.hex_e3.hex_8d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01796
import Theorems.hex_90.hex_60.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01797
import Theorems.hex_02.hex_02.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01798
import Theorems.hex_01.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01799
import Theorems.hex_6d.hex_ab.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01800

theorem solution (n : Nat)
    (hn : 665289962371 < n) (hupper : n <= 755098777861) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_708760284059 : n ≤ 708760284059 then
    if h_685809361249 : n ≤ 685809361249 then
      if h_675471033407 : n ≤ 675471033407 then
        if h_670360992589 : n ≤ 670360992589 then
          if h_666975989851 : n ≤ 666975989851 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01751 n (by omega) (by omega)
          else
            if h_668666329537 : n ≤ 668666329537 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01752 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01753 n (by omega) (by omega)
        else
          if h_672059990143 : n ≤ 672059990143 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01754 n (by omega) (by omega)
          else
            if h_673763333351 : n ≤ 673763333351 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01755 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01756 n (by omega) (by omega)
      else
        if h_680620388083 : n ≤ 680620388083 then
          if h_677183101783 : n ≤ 677183101783 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01757 n (by omega) (by omega)
          else
            if h_678899549567 : n ≤ 678899549567 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01758 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01759 n (by omega) (by omega)
        else
          if h_682345628593 : n ≤ 682345628593 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01760 n (by omega) (by omega)
          else
            if h_684075282463 : n ≤ 684075282463 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01761 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01762 n (by omega) (by omega)
    else
      if h_696307397623 : n ≤ 696307397623 then
        if h_691038261209 : n ≤ 691038261209 then
          if h_687547876381 : n ≤ 687547876381 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01763 n (by omega) (by omega)
          else
            if h_689290839173 : n ≤ 689290839173 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01764 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01765 n (by omega) (by omega)
        else
          if h_692790153919 : n ≤ 692790153919 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01766 n (by omega) (by omega)
          else
            if h_694546528861 : n ≤ 694546528861 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01767 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01768 n (by omega) (by omega)
      else
        if h_701617082951 : n ≤ 701617082951 then
          if h_698072771813 : n ≤ 698072771813 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01769 n (by omega) (by omega)
          else
            if h_699842663029 : n ≤ 699842663029 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01770 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01771 n (by omega) (by omega)
        else
          if h_705179555741 : n ≤ 705179555741 then
            if h_703396043291 : n ≤ 703396043291 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01772 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01773 n (by omega) (by omega)
          else
            if h_706967632073 : n ≤ 706967632073 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01774 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01775 n (by omega) (by omega)
  else
    if h_730633340659 : n ≤ 730633340659 then
      if h_719612948381 : n ≤ 719612948381 then
        if h_714165812221 : n ≤ 714165812221 then
          if h_710557523537 : n ≤ 710557523537 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01776 n (by omega) (by omega)
          else
            if h_712359362251 : n ≤ 712359362251 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01777 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01778 n (by omega) (by omega)
        else
          if h_715976885251 : n ≤ 715976885251 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01779 n (by omega) (by omega)
          else
            if h_717792593369 : n ≤ 717792593369 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01780 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01781 n (by omega) (by omega)
      else
        if h_725102016013 : n ≤ 725102016013 then
          if h_721437962549 : n ≤ 721437962549 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01782 n (by omega) (by omega)
          else
            if h_723267647737 : n ≤ 723267647737 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01783 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01784 n (by omega) (by omega)
        else
          if h_726941079503 : n ≤ 726941079503 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01785 n (by omega) (by omega)
          else
            if h_728784850333 : n ≤ 728784850333 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01786 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01787 n (by omega) (by omega)
    else
      if h_741824076589 : n ≤ 741824076589 then
        if h_736207250561 : n ≤ 736207250561 then
          if h_732486562673 : n ≤ 732486562673 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01788 n (by omega) (by omega)
          else
            if h_734344528531 : n ≤ 734344528531 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01789 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01790 n (by omega) (by omega)
        else
          if h_738074741069 : n ≤ 738074741069 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01791 n (by omega) (by omega)
          else
            if h_739947012247 : n ≤ 739947012247 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01792 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01793 n (by omega) (by omega)
      else
        if h_747484152277 : n ≤ 747484152277 then
          if h_743705946433 : n ≤ 743705946433 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01794 n (by omega) (by omega)
          else
            if h_745592634179 : n ≤ 745592634179 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01795 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01796 n (by omega) (by omega)
        else
          if h_751281729403 : n ≤ 751281729403 then
            if h_749380513187 : n ≤ 749380513187 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01797 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01798 n (by omega) (by omega)
          else
            if h_753187813307 : n ≤ 753187813307 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01799 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01800 n (by omega) (by omega)
