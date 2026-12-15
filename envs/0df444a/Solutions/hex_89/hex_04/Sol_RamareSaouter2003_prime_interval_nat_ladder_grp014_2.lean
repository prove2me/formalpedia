-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp014
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:46.943743+00:00
-- url     : https://prove2.me/submissions/cae7c875-266a-4c40-bef4-c563499f1ba7

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_ad.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00651
import Theorems.hex_50.hex_28.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00652
import Theorems.hex_5f.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00653
import Theorems.hex_be.hex_bf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00654
import Theorems.hex_7b.hex_e3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00655
import Theorems.hex_7f.hex_76.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00656
import Theorems.hex_21.hex_62.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00657
import Theorems.hex_19.hex_61.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00658
import Theorems.hex_ce.hex_8b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00659
import Theorems.hex_cb.hex_be.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00660
import Theorems.hex_c0.hex_74.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00661
import Theorems.hex_f2.hex_71.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00662
import Theorems.hex_d6.hex_e7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00663
import Theorems.hex_81.hex_82.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00664
import Theorems.hex_79.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00665
import Theorems.hex_61.hex_3e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00666
import Theorems.hex_7c.hex_93.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00667
import Theorems.hex_a5.hex_30.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00668
import Theorems.hex_37.hex_e8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00669
import Theorems.hex_55.hex_d5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00670
import Theorems.hex_ce.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00671
import Theorems.hex_a4.hex_22.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00672
import Theorems.hex_21.hex_63.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00673
import Theorems.hex_68.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00674
import Theorems.hex_d1.hex_bb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00675
import Theorems.hex_40.hex_80.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00676
import Theorems.hex_20.hex_c6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00677
import Theorems.hex_0a.hex_fe.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00678
import Theorems.hex_32.hex_de.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00679
import Theorems.hex_db.hex_c6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00680
import Theorems.hex_8d.hex_ff.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00681
import Theorems.hex_ed.hex_98.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00682
import Theorems.hex_b5.hex_27.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00683
import Theorems.hex_10.hex_d1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00684
import Theorems.hex_6e.hex_66.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00685
import Theorems.hex_03.hex_47.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00686
import Theorems.hex_33.hex_b0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00687
import Theorems.hex_23.hex_f4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00688
import Theorems.hex_fe.hex_4b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00689
import Theorems.hex_ae.hex_16.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00690
import Theorems.hex_38.hex_a2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00691
import Theorems.hex_4c.hex_c8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00692
import Theorems.hex_5b.hex_e2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00693
import Theorems.hex_b3.hex_52.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00694
import Theorems.hex_49.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00695
import Theorems.hex_8a.hex_7c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00696
import Theorems.hex_52.hex_ca.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00697
import Theorems.hex_33.hex_28.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00698
import Theorems.hex_12.hex_8f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00699
import Theorems.hex_1d.hex_48.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00700

theorem solution (n : Nat)
    (hn : 45340845131 < n) (hupper : n <= 50809618939) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_47995645441 : n ≤ 47995645441 then
    if h_46595878339 : n ≤ 46595878339 then
      if h_45963981439 : n ≤ 45963981439 then
        if h_45651325999 : n ≤ 45651325999 then
          if h_45444098093 : n ≤ 45444098093 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00651 n (by omega) (by omega)
          else
            if h_45547591517 : n ≤ 45547591517 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00652 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00653 n (by omega) (by omega)
        else
          if h_45755302079 : n ≤ 45755302079 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00654 n (by omega) (by omega)
          else
            if h_45859520363 : n ≤ 45859520363 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00655 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00656 n (by omega) (by omega)
      else
        if h_46278826949 : n ≤ 46278826949 then
          if h_46068685807 : n ≤ 46068685807 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00657 n (by omega) (by omega)
          else
            if h_46173634151 : n ≤ 46173634151 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00658 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00659 n (by omega) (by omega)
        else
          if h_46384264867 : n ≤ 46384264867 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00660 n (by omega) (by omega)
          else
            if h_46489948487 : n ≤ 46489948487 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00661 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00662 n (by omega) (by omega)
    else
      if h_47236662047 : n ≤ 47236662047 then
        if h_46915151431 : n ≤ 46915151431 then
          if h_46702055077 : n ≤ 46702055077 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00663 n (by omega) (by omega)
          else
            if h_46808479271 : n ≤ 46808479271 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00664 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00665 n (by omega) (by omega)
        else
          if h_47022072221 : n ≤ 47022072221 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00666 n (by omega) (by omega)
          else
            if h_47129242249 : n ≤ 47129242249 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00667 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00668 n (by omega) (by omega)
      else
        if h_47560426321 : n ≤ 47560426321 then
          if h_47344332283 : n ≤ 47344332283 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00669 n (by omega) (by omega)
          else
            if h_47452253509 : n ≤ 47452253509 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00670 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00671 n (by omega) (by omega)
        else
          if h_47777529103 : n ≤ 47777529103 then
            if h_47668851301 : n ≤ 47668851301 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00672 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00673 n (by omega) (by omega)
          else
            if h_47886460301 : n ≤ 47886460301 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00674 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00675 n (by omega) (by omega)
  else
    if h_49325900831 : n ≤ 49325900831 then
      if h_48656124373 : n ≤ 48656124373 then
        if h_48324730969 : n ≤ 48324730969 then
          if h_48105085211 : n ≤ 48105085211 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00676 n (by omega) (by omega)
          else
            if h_48214780157 : n ≤ 48214780157 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00677 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00678 n (by omega) (by omega)
        else
          if h_48434938199 : n ≤ 48434938199 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00679 n (by omega) (by omega)
          else
            if h_48545402471 : n ≤ 48545402471 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00680 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00681 n (by omega) (by omega)
      else
        if h_48989842061 : n ≤ 48989842061 then
          if h_48767104513 : n ≤ 48767104513 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00682 n (by omega) (by omega)
          else
            if h_48878343551 : n ≤ 48878343551 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00683 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00684 n (by omega) (by omega)
        else
          if h_49101600721 : n ≤ 49101600721 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00685 n (by omega) (by omega)
          else
            if h_49213620101 : n ≤ 49213620101 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00686 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00687 n (by omega) (by omega)
    else
      if h_50005108369 : n ≤ 50005108369 then
        if h_49664317193 : n ≤ 49664317193 then
          if h_49438443367 : n ≤ 49438443367 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00688 n (by omega) (by omega)
          else
            if h_49551248623 : n ≤ 49551248623 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00689 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00690 n (by omega) (by omega)
        else
          if h_49777649521 : n ≤ 49777649521 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00691 n (by omega) (by omega)
          else
            if h_49891246369 : n ≤ 49891246369 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00692 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00693 n (by omega) (by omega)
      else
        if h_50348291437 : n ≤ 50348291437 then
          if h_50119236107 : n ≤ 50119236107 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00694 n (by omega) (by omega)
          else
            if h_50233630253 : n ≤ 50233630253 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00695 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00696 n (by omega) (by omega)
        else
          if h_50578417321 : n ≤ 50578417321 then
            if h_50463220211 : n ≤ 50463220211 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00697 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00698 n (by omega) (by omega)
          else
            if h_50693883367 : n ≤ 50693883367 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00699 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00700 n (by omega) (by omega)
