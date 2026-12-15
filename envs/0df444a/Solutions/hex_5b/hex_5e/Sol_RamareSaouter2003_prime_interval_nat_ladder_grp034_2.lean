-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp034
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:25.291554+00:00
-- url     : https://prove2.me/submissions/4c8e92a7-c7c6-46cd-af91-d895a6fe19af

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_2d.hex_28.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01651
import Theorems.hex_a7.hex_b0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01652
import Theorems.hex_41.hex_fb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01653
import Theorems.hex_70.hex_b5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01654
import Theorems.hex_12.hex_95.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01655
import Theorems.hex_57.hex_9e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01656
import Theorems.hex_f4.hex_e1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01657
import Theorems.hex_5b.hex_01.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01658
import Theorems.hex_44.hex_a7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01659
import Theorems.hex_4c.hex_5e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01660
import Theorems.hex_c0.hex_45.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01661
import Theorems.hex_fd.hex_a7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01662
import Theorems.hex_4a.hex_af.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01663
import Theorems.hex_fe.hex_4f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01664
import Theorems.hex_92.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01665
import Theorems.hex_83.hex_b9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01666
import Theorems.hex_84.hex_7c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01667
import Theorems.hex_f8.hex_c8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01668
import Theorems.hex_0f.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01669
import Theorems.hex_75.hex_be.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01670
import Theorems.hex_31.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01671
import Theorems.hex_d1.hex_56.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01672
import Theorems.hex_60.hex_25.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01673
import Theorems.hex_c2.hex_ec.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01674
import Theorems.hex_d5.hex_31.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01675
import Theorems.hex_a2.hex_f5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01676
import Theorems.hex_14.hex_60.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01677
import Theorems.hex_22.hex_ec.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01678
import Theorems.hex_eb.hex_c7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01679
import Theorems.hex_26.hex_93.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01680
import Theorems.hex_48.hex_da.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01681
import Theorems.hex_81.hex_e1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01682
import Theorems.hex_42.hex_80.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01683
import Theorems.hex_eb.hex_69.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01684
import Theorems.hex_cd.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01685
import Theorems.hex_fb.hex_c3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01686
import Theorems.hex_02.hex_ac.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01687
import Theorems.hex_d2.hex_27.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01688
import Theorems.hex_7c.hex_79.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01689
import Theorems.hex_13.hex_39.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01690
import Theorems.hex_95.hex_fe.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01691
import Theorems.hex_d4.hex_10.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01692
import Theorems.hex_7c.hex_21.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01693
import Theorems.hex_c0.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01694
import Theorems.hex_ad.hex_0e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01695
import Theorems.hex_4b.hex_d4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01696
import Theorems.hex_8b.hex_11.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01697
import Theorems.hex_cc.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01698
import Theorems.hex_91.hex_2e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01699
import Theorems.hex_c3.hex_ef.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01700

theorem solution (n : Nat)
    (hn : 516674572321 < n) (hupper : n <= 586248983429) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_550353355177 : n ≤ 550353355177 then
    if h_532572665441 : n ≤ 532572665441 then
      if h_524562839041 : n ≤ 524562839041 then
        if h_520603627667 : n ≤ 520603627667 then
          if h_517980921169 : n ≤ 517980921169 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01651 n (by omega) (by omega)
          else
            if h_519290603323 : n ≤ 519290603323 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01652 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01653 n (by omega) (by omega)
        else
          if h_521920002647 : n ≤ 521920002647 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01654 n (by omega) (by omega)
          else
            if h_523239736939 : n ≤ 523239736939 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01655 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01656 n (by omega) (by omega)
      else
        if h_528552439763 : n ≤ 528552439763 then
          if h_525889317799 : n ≤ 525889317799 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01657 n (by omega) (by omega)
          else
            if h_527219181673 : n ≤ 527219181673 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01658 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01659 n (by omega) (by omega)
        else
          if h_529889100553 : n ≤ 529889100553 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01660 n (by omega) (by omega)
          else
            if h_531229172863 : n ≤ 531229172863 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01661 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01662 n (by omega) (by omega)
    else
      if h_540705941981 : n ≤ 540705941981 then
        if h_536623753117 : n ≤ 536623753117 then
          if h_533919587153 : n ≤ 533919587153 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01663 n (by omega) (by omega)
          else
            if h_535269946811 : n ≤ 535269946811 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01664 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01665 n (by omega) (by omega)
        else
          if h_537981015211 : n ≤ 537981015211 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01666 n (by omega) (by omega)
          else
            if h_539341741843 : n ≤ 539341741843 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01667 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01668 n (by omega) (by omega)
      else
        if h_544819472849 : n ≤ 544819472849 then
          if h_542073624553 : n ≤ 542073624553 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01669 n (by omega) (by omega)
          else
            if h_543444798529 : n ≤ 543444798529 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01670 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01671 n (by omega) (by omega)
        else
          if h_547579358941 : n ≤ 547579358941 then
            if h_546197656651 : n ≤ 546197656651 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01672 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01673 n (by omega) (by omega)
          else
            if h_548964588763 : n ≤ 548964588763 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01674 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01675 n (by omega) (by omega)
  else
    if h_567297747521 : n ≤ 567297747521 then
      if h_558760734089 : n ≤ 558760734089 then
        if h_554540965169 : n ≤ 554540965169 then
          if h_551745667201 : n ≤ 551745667201 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01676 n (by omega) (by omega)
          else
            if h_553141534157 : n ≤ 553141534157 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01677 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01678 n (by omega) (by omega)
        else
          if h_555943969313 : n ≤ 555943969313 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01679 n (by omega) (by omega)
          else
            if h_557350555907 : n ≤ 557350555907 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01680 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01681 n (by omega) (by omega)
      else
        if h_563012911229 : n ≤ 563012911229 then
          if h_560174513189 : n ≤ 560174513189 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01682 n (by omega) (by omega)
          else
            if h_561591902467 : n ≤ 561591902467 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01683 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01684 n (by omega) (by omega)
        else
          if h_564437548607 : n ≤ 564437548607 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01685 n (by omega) (by omega)
          else
            if h_565865824291 : n ≤ 565865824291 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01686 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01687 n (by omega) (by omega)
    else
      if h_575966412701 : n ≤ 575966412701 then
        if h_571615496369 : n ≤ 571615496369 then
          if h_568733327641 : n ≤ 568733327641 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01688 n (by omega) (by omega)
          else
            if h_570172574099 : n ≤ 570172574099 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01689 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01690 n (by omega) (by omega)
        else
          if h_573062103899 : n ≤ 573062103899 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01691 n (by omega) (by omega)
          else
            if h_574512406163 : n ≤ 574512406163 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01692 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01693 n (by omega) (by omega)
      else
        if h_580350753583 : n ≤ 580350753583 then
          if h_577424133103 : n ≤ 577424133103 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01694 n (by omega) (by omega)
          else
            if h_578885576833 : n ≤ 578885576833 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01695 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01696 n (by omega) (by omega)
        else
          if h_583292344519 : n ≤ 583292344519 then
            if h_581819672939 : n ≤ 581819672939 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01697 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01698 n (by omega) (by omega)
          else
            if h_584768778149 : n ≤ 584768778149 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01699 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01700 n (by omega) (by omega)
