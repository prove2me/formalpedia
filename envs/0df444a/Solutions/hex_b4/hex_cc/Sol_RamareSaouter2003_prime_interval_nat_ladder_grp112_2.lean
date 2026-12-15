-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp112
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:35.376365+00:00
-- url     : https://prove2.me/submissions/9522ec2e-6665-4617-b025-25ab0f917b5a

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_11.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05551
import Theorems.hex_61.hex_d9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05552
import Theorems.hex_2b.hex_df.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05553
import Theorems.hex_68.hex_93.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05554
import Theorems.hex_c2.hex_d3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05555
import Theorems.hex_36.hex_71.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05556
import Theorems.hex_1d.hex_c7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05557
import Theorems.hex_06.hex_a3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05558
import Theorems.hex_d3.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05559
import Theorems.hex_b3.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05560
import Theorems.hex_f8.hex_01.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05561
import Theorems.hex_2f.hex_7c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05562
import Theorems.hex_35.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05563
import Theorems.hex_b9.hex_36.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05564
import Theorems.hex_35.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05565
import Theorems.hex_d4.hex_13.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05566
import Theorems.hex_27.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05567
import Theorems.hex_36.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05568
import Theorems.hex_06.hex_c8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05569
import Theorems.hex_cb.hex_73.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05570
import Theorems.hex_17.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05571
import Theorems.hex_24.hex_72.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05572
import Theorems.hex_d6.hex_04.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05573
import Theorems.hex_03.hex_b0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05574
import Theorems.hex_cb.hex_79.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05575
import Theorems.hex_7e.hex_4c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05576
import Theorems.hex_11.hex_50.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05577
import Theorems.hex_40.hex_34.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05578
import Theorems.hex_7b.hex_d7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05579
import Theorems.hex_b6.hex_48.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05580
import Theorems.hex_cd.hex_82.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05581
import Theorems.hex_68.hex_25.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05582
import Theorems.hex_18.hex_28.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05583
import Theorems.hex_dc.hex_dd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05584
import Theorems.hex_3d.hex_6f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05585
import Theorems.hex_6f.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05586
import Theorems.hex_eb.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05587
import Theorems.hex_5c.hex_f1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05588
import Theorems.hex_e1.hex_10.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05589
import Theorems.hex_49.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05590
import Theorems.hex_30.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05591
import Theorems.hex_da.hex_0d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05592
import Theorems.hex_1c.hex_82.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05593
import Theorems.hex_f5.hex_36.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05594
import Theorems.hex_7f.hex_f8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05595
import Theorems.hex_ef.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05596
import Theorems.hex_6c.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05597
import Theorems.hex_33.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05598
import Theorems.hex_27.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05599
import Theorems.hex_fc.hex_b5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05600

theorem solution (n : Nat)
    (hn : 14733209110173557 < n) (hupper : n <= 16970173954204477) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_15812172902451193 : n ≤ 15812172902451193 then
    if h_15241595804357653 : n ≤ 15241595804357653 then
      if h_14985241305956879 : n ≤ 14985241305956879 then
        if h_14858685340660267 : n ≤ 14858685340660267 then
          if h_14774920622543051 : n ≤ 14774920622543051 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05551 n (by omega) (by omega)
          else
            if h_14816736861943901 : n ≤ 14816736861943901 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05552 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05553 n (by omega) (by omega)
        else
          if h_14900750246077781 : n ≤ 14900750246077781 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05554 n (by omega) (by omega)
          else
            if h_14942938171941673 : n ≤ 14942938171941673 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05555 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05556 n (by omega) (by omega)
      else
        if h_15112875831131017 : n ≤ 15112875831131017 then
          if h_15027665779560911 : n ≤ 15027665779560911 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05557 n (by omega) (by omega)
          else
            if h_15070212083731397 : n ≤ 15070212083731397 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05558 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05559 n (by omega) (by omega)
        else
          if h_15155663653882537 : n ≤ 15155663653882537 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05560 n (by omega) (by omega)
          else
            if h_15198566196215621 : n ≤ 15198566196215621 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05561 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05562 n (by omega) (by omega)
    else
      if h_15502343146183763 : n ≤ 15502343146183763 then
        if h_15371413827532723 : n ≤ 15371413827532723 then
          if h_15284749039367701 : n ≤ 15284749039367701 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05563 n (by omega) (by omega)
          else
            if h_15328019477011391 : n ≤ 15328019477011391 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05564 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05565 n (by omega) (by omega)
        else
          if h_15414934823078383 : n ≤ 15414934823078383 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05566 n (by omega) (by omega)
          else
            if h_15458578008943549 : n ≤ 15458578008943549 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05567 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05568 n (by omega) (by omega)
      else
        if h_15634372618972649 : n ≤ 15634372618972649 then
          if h_15546231001854467 : n ≤ 15546231001854467 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05569 n (by omega) (by omega)
          else
            if h_15590239571720563 : n ≤ 15590239571720563 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05570 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05571 n (by omega) (by omega)
        else
          if h_15723024716193947 : n ≤ 15723024716193947 then
            if h_15678638166390421 : n ≤ 15678638166390421 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05572 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05573 n (by omega) (by omega)
          else
            if h_15767534785123879 : n ≤ 15767534785123879 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05574 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05575 n (by omega) (by omega)
  else
    if h_16357803889037557 : n ≤ 16357803889037557 then
      if h_16082681006433047 : n ≤ 16082681006433047 then
        if h_15946852243231837 : n ≤ 15946852243231837 then
          if h_15856940855284043 : n ≤ 15856940855284043 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05576 n (by omega) (by omega)
          else
            if h_15901831356519949 : n ≤ 15901831356519949 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05577 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05578 n (by omega) (by omega)
        else
          if h_15992002264085999 : n ≤ 15992002264085999 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05579 n (by omega) (by omega)
          else
            if h_16037277170371447 : n ≤ 16037277170371447 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05580 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05581 n (by omega) (by omega)
      else
        if h_16219666013840131 : n ≤ 16219666013840131 then
          if h_16128211753489067 : n ≤ 16128211753489067 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05582 n (by omega) (by omega)
          else
            if h_16173875026537517 : n ≤ 16173875026537517 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05583 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05584 n (by omega) (by omega)
        else
          if h_16265579370939007 : n ≤ 16265579370939007 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05585 n (by omega) (by omega)
          else
            if h_16311623793237701 : n ≤ 16311623793237701 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05586 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05587 n (by omega) (by omega)
    else
      if h_16637646782494753 : n ≤ 16637646782494753 then
        if h_16497133750462829 : n ≤ 16497133750462829 then
          if h_16404116888993497 : n ≤ 16404116888993497 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05588 n (by omega) (by omega)
          else
            if h_16450561797995539 : n ≤ 16450561797995539 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05589 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05590 n (by omega) (by omega)
        else
          if h_16543837645432567 : n ≤ 16543837645432567 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05591 n (by omega) (by omega)
          else
            if h_16590676605916667 : n ≤ 16590676605916667 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05592 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05593 n (by omega) (by omega)
      else
        if h_16779350503771783 : n ≤ 16779350503771783 then
          if h_16684748706519343 : n ≤ 16684748706519343 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05594 n (by omega) (by omega)
          else
            if h_16731978792089023 : n ≤ 16731978792089023 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05595 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05596 n (by omega) (by omega)
        else
          if h_16874494337569721 : n ≤ 16874494337569721 then
            if h_16826855330750149 : n ≤ 16826855330750149 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05597 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05598 n (by omega) (by omega)
          else
            if h_16922264168740919 : n ≤ 16922264168740919 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05599 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05600 n (by omega) (by omega)
