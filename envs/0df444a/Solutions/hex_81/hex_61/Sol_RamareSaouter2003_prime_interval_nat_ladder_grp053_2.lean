-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp053
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:08.250646+00:00
-- url     : https://prove2.me/submissions/3620ed35-67d0-4b27-afe5-08dda4dd164a

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_e1.hex_70.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02601
import Theorems.hex_46.hex_76.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02602
import Theorems.hex_43.hex_6b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02603
import Theorems.hex_2b.hex_49.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02604
import Theorems.hex_1c.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02605
import Theorems.hex_f5.hex_77.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02606
import Theorems.hex_0e.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02607
import Theorems.hex_88.hex_f1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02608
import Theorems.hex_f6.hex_2c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02609
import Theorems.hex_71.hex_af.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02610
import Theorems.hex_56.hex_3b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02611
import Theorems.hex_e0.hex_7b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02612
import Theorems.hex_4d.hex_fe.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02613
import Theorems.hex_7b.hex_32.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02614
import Theorems.hex_5e.hex_81.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02615
import Theorems.hex_37.hex_d8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02616
import Theorems.hex_6a.hex_64.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02617
import Theorems.hex_58.hex_f4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02618
import Theorems.hex_99.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02619
import Theorems.hex_6c.hex_9f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02620
import Theorems.hex_d6.hex_2a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02621
import Theorems.hex_9a.hex_8a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02622
import Theorems.hex_c8.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02623
import Theorems.hex_69.hex_1f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02624
import Theorems.hex_c3.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02625
import Theorems.hex_b0.hex_9f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02626
import Theorems.hex_2e.hex_2b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02627
import Theorems.hex_48.hex_1b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02628
import Theorems.hex_b9.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02629
import Theorems.hex_f5.hex_eb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02630
import Theorems.hex_c0.hex_53.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02631
import Theorems.hex_df.hex_f9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02632
import Theorems.hex_97.hex_df.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02633
import Theorems.hex_ca.hex_d4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02634
import Theorems.hex_68.hex_fc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02635
import Theorems.hex_c0.hex_24.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02636
import Theorems.hex_f4.hex_9f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02637
import Theorems.hex_c3.hex_39.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02638
import Theorems.hex_6e.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02639
import Theorems.hex_11.hex_76.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02640
import Theorems.hex_4a.hex_86.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02641
import Theorems.hex_1c.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02642
import Theorems.hex_4e.hex_d1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02643
import Theorems.hex_98.hex_b2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02644
import Theorems.hex_5e.hex_15.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02645
import Theorems.hex_f2.hex_d3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02646
import Theorems.hex_22.hex_a1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02647
import Theorems.hex_2e.hex_2a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02648
import Theorems.hex_cc.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02649
import Theorems.hex_46.hex_15.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02650

theorem solution (n : Nat)
    (hn : 5645912403713 < n) (hupper : n <= 6388603926769) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_6005788720237 : n ≤ 6005788720237 then
    if h_5815879162993 : n ≤ 5815879162993 then
      if h_5730265639949 : n ≤ 5730265639949 then
        if h_5687932651837 : n ≤ 5687932651837 then
          if h_5659884547007 : n ≤ 5659884547007 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02601 n (by omega) (by omega)
          else
            if h_5673891267953 : n ≤ 5673891267953 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02602 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02603 n (by omega) (by omega)
        else
          if h_5702008784449 : n ≤ 5702008784449 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02604 n (by omega) (by omega)
          else
            if h_5716119751751 : n ≤ 5716119751751 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02605 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02606 n (by omega) (by omega)
      else
        if h_5772913695473 : n ≤ 5772913695473 then
          if h_5744446535539 : n ≤ 5744446535539 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02607 n (by omega) (by omega)
          else
            if h_5758662525107 : n ≤ 5758662525107 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02608 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02609 n (by omega) (by omega)
        else
          if h_5787200133751 : n ≤ 5787200133751 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02610 n (by omega) (by omega)
          else
            if h_5801521927081 : n ≤ 5801521927081 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02611 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02612 n (by omega) (by omega)
    else
      if h_5902771802243 : n ≤ 5902771802243 then
        if h_5859164405377 : n ≤ 5859164405377 then
          if h_5830271929459 : n ≤ 5830271929459 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02613 n (by omega) (by omega)
          else
            if h_5844700314191 : n ≤ 5844700314191 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02614 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02615 n (by omega) (by omega)
        else
          if h_5873664291379 : n ≤ 5873664291379 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02616 n (by omega) (by omega)
          else
            if h_5888200060637 : n ≤ 5888200060637 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02617 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02618 n (by omega) (by omega)
      else
        if h_5946703751477 : n ≤ 5946703751477 then
          if h_5917379605073 : n ≤ 5917379605073 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02619 n (by omega) (by omega)
          else
            if h_5932023558323 : n ≤ 5932023558323 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02620 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02621 n (by omega) (by omega)
        else
          if h_5976173216537 : n ≤ 5976173216537 then
            if h_5961420274261 : n ≤ 5961420274261 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02622 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02623 n (by omega) (by omega)
          else
            if h_5990962668329 : n ≤ 5990962668329 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02624 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02625 n (by omega) (by omega)
  else
    if h_6186589337587 : n ≤ 6186589337587 then
      if h_6095518719593 : n ≤ 6095518719593 then
        if h_6050487382853 : n ≤ 6050487382853 then
          if h_6020651462747 : n ≤ 6020651462747 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02626 n (by omega) (by omega)
          else
            if h_6035550986587 : n ≤ 6035550986587 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02627 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02628 n (by omega) (by omega)
        else
          if h_6065460742753 : n ≤ 6065460742753 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02629 n (by omega) (by omega)
          else
            if h_6080471157769 : n ≤ 6080471157769 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02630 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02631 n (by omega) (by omega)
      else
        if h_6140885206283 : n ≤ 6140885206283 then
          if h_6110603520179 : n ≤ 6110603520179 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02632 n (by omega) (by omega)
          else
            if h_6125725651553 : n ≤ 6125725651553 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02633 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02634 n (by omega) (by omega)
        else
          if h_6156082276957 : n ≤ 6156082276957 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02635 n (by omega) (by omega)
          else
            if h_6171316956373 : n ≤ 6171316956373 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02636 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02637 n (by omega) (by omega)
    else
      if h_6279020603497 : n ≤ 6279020603497 then
        if h_6232633625903 : n ≤ 6232633625903 then
          if h_6201899513699 : n ≤ 6201899513699 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02638 n (by omega) (by omega)
          else
            if h_6217247578537 : n ≤ 6217247578537 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02639 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02640 n (by omega) (by omega)
        else
          if h_6248057749669 : n ≤ 6248057749669 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02641 n (by omega) (by omega)
          else
            if h_6263520043969 : n ≤ 6263520043969 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02642 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02643 n (by omega) (by omega)
      else
        if h_6325752820711 : n ≤ 6325752820711 then
          if h_6294559522781 : n ≤ 6294559522781 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02644 n (by omega) (by omega)
          else
            if h_6310136896787 : n ≤ 6310136896787 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02645 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02646 n (by omega) (by omega)
        else
          if h_6357100699931 : n ≤ 6357100699931 then
            if h_6341407389839 : n ≤ 6341407389839 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02647 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02648 n (by omega) (by omega)
          else
            if h_6372832846903 : n ≤ 6372832846903 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02649 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02650 n (by omega) (by omega)
