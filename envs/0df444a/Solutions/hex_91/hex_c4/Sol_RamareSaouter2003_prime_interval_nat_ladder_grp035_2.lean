-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp035
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:25.317611+00:00
-- url     : https://prove2.me/submissions/e23d661a-739f-4a9f-8265-fa5d475f0f14

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_ba.hex_84.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01701
import Theorems.hex_cf.hex_cd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01702
import Theorems.hex_75.hex_ac.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01703
import Theorems.hex_24.hex_6f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01704
import Theorems.hex_c8.hex_7d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01705
import Theorems.hex_fd.hex_37.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01706
import Theorems.hex_40.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01707
import Theorems.hex_db.hex_d9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01708
import Theorems.hex_6d.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01709
import Theorems.hex_ac.hex_56.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01710
import Theorems.hex_72.hex_f2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01711
import Theorems.hex_56.hex_3b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01712
import Theorems.hex_b4.hex_bf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01713
import Theorems.hex_82.hex_a7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01714
import Theorems.hex_3d.hex_35.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01715
import Theorems.hex_18.hex_b7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01716
import Theorems.hex_6e.hex_5e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01717
import Theorems.hex_0a.hex_cc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01718
import Theorems.hex_9c.hex_06.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01719
import Theorems.hex_6b.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01720
import Theorems.hex_22.hex_3d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01721
import Theorems.hex_96.hex_fb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01722
import Theorems.hex_4a.hex_03.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01723
import Theorems.hex_12.hex_4b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01724
import Theorems.hex_f6.hex_01.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01725
import Theorems.hex_d3.hex_ca.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01726
import Theorems.hex_7b.hex_a2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01727
import Theorems.hex_18.hex_bb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01728
import Theorems.hex_ab.hex_37.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01729
import Theorems.hex_fa.hex_e7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01730
import Theorems.hex_f8.hex_87.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01731
import Theorems.hex_23.hex_dd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01732
import Theorems.hex_e7.hex_1f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01733
import Theorems.hex_14.hex_e3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01734
import Theorems.hex_83.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01735
import Theorems.hex_21.hex_93.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01736
import Theorems.hex_d9.hex_55.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01737
import Theorems.hex_99.hex_f5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01738
import Theorems.hex_ff.hex_74.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01739
import Theorems.hex_12.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01740
import Theorems.hex_32.hex_c6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01741
import Theorems.hex_a8.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01742
import Theorems.hex_be.hex_58.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01743
import Theorems.hex_1d.hex_86.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01744
import Theorems.hex_a6.hex_79.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01745
import Theorems.hex_b2.hex_02.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01746
import Theorems.hex_5b.hex_35.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01747
import Theorems.hex_88.hex_7d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01748
import Theorems.hex_62.hex_6c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01749
import Theorems.hex_a4.hex_80.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01750

theorem solution (n : Nat)
    (hn : 586248983429 < n) (hupper : n <= 665289962371) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_624508782791 : n ≤ 624508782791 then
    if h_604309198267 : n ≤ 604309198267 then
      if h_595209965573 : n ≤ 595209965573 then
        if h_590712326389 : n ≤ 590712326389 then
          if h_587732970059 : n ≤ 587732970059 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01701 n (by omega) (by omega)
          else
            if h_589220747777 : n ≤ 589220747777 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01702 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01703 n (by omega) (by omega)
        else
          if h_592207715683 : n ≤ 592207715683 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01704 n (by omega) (by omega)
          else
            if h_593706925489 : n ≤ 593706925489 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01705 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01706 n (by omega) (by omega)
      else
        if h_599742166729 : n ≤ 599742166729 then
          if h_596716845773 : n ≤ 596716845773 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01707 n (by omega) (by omega)
          else
            if h_598227576229 : n ≤ 598227576229 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01708 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01709 n (by omega) (by omega)
        else
          if h_601260627259 : n ≤ 601260627259 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01710 n (by omega) (by omega)
          else
            if h_602782967741 : n ≤ 602782967741 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01711 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01712 n (by omega) (by omega)
    else
      if h_613548834383 : n ≤ 613548834383 then
        if h_608911330189 : n ≤ 608911330189 then
          if h_605839328813 : n ≤ 605839328813 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01713 n (by omega) (by omega)
          else
            if h_607373369419 : n ≤ 607373369419 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01714 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01715 n (by omega) (by omega)
        else
          if h_610453221151 : n ≤ 610453221151 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01716 n (by omega) (by omega)
          else
            if h_611999052409 : n ≤ 611999052409 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01717 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01718 n (by omega) (by omega)
      else
        if h_618221985613 : n ≤ 618221985613 then
          if h_615102577069 : n ≤ 615102577069 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01719 n (by omega) (by omega)
          else
            if h_616660290737 : n ≤ 616660290737 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01720 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01721 n (by omega) (by omega)
        else
          if h_621357360073 : n ≤ 621357360073 then
            if h_619787671973 : n ≤ 619787671973 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01722 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01723 n (by omega) (by omega)
          else
            if h_622931060233 : n ≤ 622931060233 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01724 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01725 n (by omega) (by omega)
  else
    if h_643759006883 : n ≤ 643759006883 then
      if h_634060172173 : n ≤ 634060172173 then
        if h_629266189037 : n ≤ 629266189037 then
          if h_626090538209 : n ≤ 626090538209 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01726 n (by omega) (by omega)
          else
            if h_627676336849 : n ≤ 627676336849 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01727 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01728 n (by omega) (by omega)
        else
          if h_630860105327 : n ≤ 630860105327 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01729 n (by omega) (by omega)
          else
            if h_632458096219 : n ≤ 632458096219 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01730 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01731 n (by omega) (by omega)
      else
        if h_638891016167 : n ≤ 638891016167 then
          if h_635666343791 : n ≤ 635666343791 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01732 n (by omega) (by omega)
          else
            if h_637276621559 : n ≤ 637276621559 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01733 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01734 n (by omega) (by omega)
        else
          if h_640509538129 : n ≤ 640509538129 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01735 n (by omega) (by omega)
          else
            if h_642132198137 : n ≤ 642132198137 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01736 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01737 n (by omega) (by omega)
    else
      if h_653607583709 : n ≤ 653607583709 then
        if h_648664432607 : n ≤ 648664432607 then
          if h_645389974997 : n ≤ 645389974997 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01738 n (by omega) (by omega)
          else
            if h_647025113347 : n ≤ 647025113347 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01739 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01740 n (by omega) (by omega)
        else
          if h_650307943567 : n ≤ 650307943567 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01741 n (by omega) (by omega)
          else
            if h_651955656907 : n ≤ 651955656907 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01742 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01743 n (by omega) (by omega)
      else
        if h_658588753201 : n ≤ 658588753201 then
          if h_655263734759 : n ≤ 655263734759 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01744 n (by omega) (by omega)
          else
            if h_656924120959 : n ≤ 656924120959 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01745 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01746 n (by omega) (by omega)
        else
          if h_661930799767 : n ≤ 661930799767 then
            if h_660257642479 : n ≤ 660257642479 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01747 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01748 n (by omega) (by omega)
          else
            if h_663608236063 : n ≤ 663608236063 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01749 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01750 n (by omega) (by omega)
