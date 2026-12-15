-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp074
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:13:33.388709+00:00
-- url     : https://prove2.me/submissions/73bd7179-d3f3-4aae-9361-024f323f496e

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_4c.hex_ff.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03651
import Theorems.hex_0a.hex_c5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03652
import Theorems.hex_fd.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03653
import Theorems.hex_b3.hex_cb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03654
import Theorems.hex_2e.hex_85.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03655
import Theorems.hex_d8.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03656
import Theorems.hex_22.hex_16.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03657
import Theorems.hex_53.hex_de.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03658
import Theorems.hex_fb.hex_2b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03659
import Theorems.hex_b5.hex_d0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03660
import Theorems.hex_c1.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03661
import Theorems.hex_33.hex_af.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03662
import Theorems.hex_52.hex_f2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03663
import Theorems.hex_d3.hex_8e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03664
import Theorems.hex_ec.hex_30.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03665
import Theorems.hex_39.hex_8e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03666
import Theorems.hex_85.hex_79.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03667
import Theorems.hex_54.hex_e9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03668
import Theorems.hex_b6.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03669
import Theorems.hex_68.hex_59.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03670
import Theorems.hex_5a.hex_79.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03671
import Theorems.hex_f2.hex_8d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03672
import Theorems.hex_b2.hex_a7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03673
import Theorems.hex_df.hex_11.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03674
import Theorems.hex_21.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03675
import Theorems.hex_3a.hex_88.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03676
import Theorems.hex_64.hex_4f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03677
import Theorems.hex_c2.hex_8c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03678
import Theorems.hex_4f.hex_6c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03679
import Theorems.hex_55.hex_55.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03680
import Theorems.hex_06.hex_ca.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03681
import Theorems.hex_72.hex_1c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03682
import Theorems.hex_a4.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03683
import Theorems.hex_85.hex_86.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03684
import Theorems.hex_35.hex_c9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03685
import Theorems.hex_73.hex_b9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03686
import Theorems.hex_ae.hex_4e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03687
import Theorems.hex_43.hex_3b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03688
import Theorems.hex_ce.hex_0d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03689
import Theorems.hex_60.hex_2d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03690
import Theorems.hex_aa.hex_60.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03691
import Theorems.hex_9b.hex_25.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03692
import Theorems.hex_f9.hex_4d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03693
import Theorems.hex_16.hex_3a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03694
import Theorems.hex_b9.hex_8c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03695
import Theorems.hex_62.hex_9a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03696
import Theorems.hex_ff.hex_7c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03697
import Theorems.hex_52.hex_48.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03698
import Theorems.hex_1a.hex_09.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03699
import Theorems.hex_88.hex_a5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03700

theorem solution (n : Nat)
    (hn : 75655853035559 < n) (hupper : n <= 85608001936621) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_80478235648859 : n ≤ 80478235648859 then
    if h_77933426489047 : n ≤ 77933426489047 then
      if h_76786195771387 : n ≤ 76786195771387 then
        if h_76218929029657 : n ≤ 76218929029657 then
          if h_75843081310757 : n ≤ 75843081310757 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03651 n (by omega) (by omega)
          else
            if h_76030772926543 : n ≤ 76030772926543 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03652 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03653 n (by omega) (by omega)
        else
          if h_76407550769513 : n ≤ 76407550769513 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03654 n (by omega) (by omega)
          else
            if h_76596639298301 : n ≤ 76596639298301 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03655 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03656 n (by omega) (by omega)
      else
        if h_77357684450549 : n ≤ 77357684450549 then
          if h_76976221346611 : n ≤ 76976221346611 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03657 n (by omega) (by omega)
          else
            if h_77166717185071 : n ≤ 77166717185071 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03658 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03659 n (by omega) (by omega)
        else
          if h_77549124309593 : n ≤ 77549124309593 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03660 n (by omega) (by omega)
          else
            if h_77741037931657 : n ≤ 77741037931657 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03661 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03662 n (by omega) (by omega)
    else
      if h_79097797505599 : n ≤ 79097797505599 then
        if h_78513453543589 : n ≤ 78513453543589 then
          if h_78126291157553 : n ≤ 78126291157553 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03663 n (by omega) (by omega)
          else
            if h_78319633115371 : n ≤ 78319633115371 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03664 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03665 n (by omega) (by omega)
        else
          if h_78707753626153 : n ≤ 78707753626153 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03666 n (by omega) (by omega)
          else
            if h_78902534550149 : n ≤ 78902534550149 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03667 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03668 n (by omega) (by omega)
      else
        if h_79686490503931 : n ≤ 79686490503931 then
          if h_79293543685231 : n ≤ 79293543685231 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03669 n (by omega) (by omega)
          else
            if h_79489774285121 : n ≤ 79489774285121 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03670 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03671 n (by omega) (by omega)
        else
          if h_80081384608417 : n ≤ 80081384608417 then
            if h_79883693543299 : n ≤ 79883693543299 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03672 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03673 n (by omega) (by omega)
          else
            if h_80279564906591 : n ≤ 80279564906591 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03674 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03675 n (by omega) (by omega)
  else
    if h_82900983998671 : n ≤ 82900983998671 then
      if h_81680627603863 : n ≤ 81680627603863 then
        if h_81077202691283 : n ≤ 81077202691283 then
          if h_80677398048823 : n ≤ 80677398048823 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03676 n (by omega) (by omega)
          else
            if h_80877053323049 : n ≤ 80877053323049 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03677 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03678 n (by omega) (by omega)
        else
          if h_81277847376541 : n ≤ 81277847376541 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03679 n (by omega) (by omega)
          else
            if h_81478988604469 : n ≤ 81478988604469 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03680 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03681 n (by omega) (by omega)
      else
        if h_82288543564879 : n ≤ 82288543564879 then
          if h_81882765606623 : n ≤ 81882765606623 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03682 n (by omega) (by omega)
          else
            if h_82085403847651 : n ≤ 82085403847651 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03683 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03684 n (by omega) (by omega)
        else
          if h_82492185999217 : n ≤ 82492185999217 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03685 n (by omega) (by omega)
          else
            if h_82696332394769 : n ≤ 82696332394769 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03686 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03687 n (by omega) (by omega)
    else
      if h_84139573232887 : n ≤ 84139573232887 then
        if h_83517982580017 : n ≤ 83517982580017 then
          if h_83106142061599 : n ≤ 83106142061599 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03688 n (by omega) (by omega)
          else
            if h_83311807836529 : n ≤ 83311807836529 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03689 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03690 n (by omega) (by omega)
        else
          if h_83724667551641 : n ≤ 83724667551641 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03691 n (by omega) (by omega)
          else
            if h_83931864014039 : n ≤ 83931864014039 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03692 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03693 n (by omega) (by omega)
      else
        if h_84765790133923 : n ≤ 84765790133923 then
          if h_84347796477101 : n ≤ 84347796477101 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03694 n (by omega) (by omega)
          else
            if h_84556535019107 : n ≤ 84556535019107 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03695 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03696 n (by omega) (by omega)
        else
          if h_85185855198679 : n ≤ 85185855198679 then
            if h_84975563099953 : n ≤ 84975563099953 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03697 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03698 n (by omega) (by omega)
          else
            if h_85396667714989 : n ≤ 85396667714989 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03699 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03700 n (by omega) (by omega)
