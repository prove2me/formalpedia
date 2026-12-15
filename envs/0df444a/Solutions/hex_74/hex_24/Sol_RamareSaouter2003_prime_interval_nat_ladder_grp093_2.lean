-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp093
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:12:55.173792+00:00
-- url     : https://prove2.me/submissions/9b2395d4-91c3-4ad3-8ca7-450d6ec97230

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_a0.hex_94.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04601
import Theorems.hex_94.hex_ef.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04602
import Theorems.hex_42.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04603
import Theorems.hex_25.hex_b6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04604
import Theorems.hex_0a.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04605
import Theorems.hex_44.hex_c8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04606
import Theorems.hex_e8.hex_2a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04607
import Theorems.hex_2a.hex_cc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04608
import Theorems.hex_f1.hex_56.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04609
import Theorems.hex_ed.hex_1f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04610
import Theorems.hex_f7.hex_ed.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04611
import Theorems.hex_b1.hex_7e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04612
import Theorems.hex_d2.hex_d9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04613
import Theorems.hex_aa.hex_da.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04614
import Theorems.hex_5a.hex_cb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04615
import Theorems.hex_84.hex_10.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04616
import Theorems.hex_ef.hex_52.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04617
import Theorems.hex_a2.hex_95.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04618
import Theorems.hex_9d.hex_da.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04619
import Theorems.hex_bc.hex_2a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04620
import Theorems.hex_33.hex_39.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04621
import Theorems.hex_dd.hex_56.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04622
import Theorems.hex_c2.hex_51.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04623
import Theorems.hex_e0.hex_ce.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04624
import Theorems.hex_15.hex_a1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04625
import Theorems.hex_74.hex_c6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04626
import Theorems.hex_d0.hex_25.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04627
import Theorems.hex_bb.hex_0c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04628
import Theorems.hex_d0.hex_03.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04629
import Theorems.hex_54.hex_04.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04630
import Theorems.hex_46.hex_61.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04631
import Theorems.hex_15.hex_6e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04632
import Theorems.hex_24.hex_6f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04633
import Theorems.hex_14.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04634
import Theorems.hex_e6.hex_d9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04635
import Theorems.hex_91.hex_d0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04636
import Theorems.hex_a9.hex_6b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04637
import Theorems.hex_c8.hex_37.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04638
import Theorems.hex_29.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04639
import Theorems.hex_e6.hex_38.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04640
import Theorems.hex_f8.hex_d6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04641
import Theorems.hex_43.hex_31.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04642
import Theorems.hex_14.hex_39.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04643
import Theorems.hex_e2.hex_1a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04644
import Theorems.hex_df.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04645
import Theorems.hex_54.hex_b3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04646
import Theorems.hex_4b.hex_36.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04647
import Theorems.hex_2b.hex_b6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04648
import Theorems.hex_8f.hex_ad.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04649
import Theorems.hex_40.hex_0d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04650

theorem solution (n : Nat)
    (hn : 1004703773149963 < n) (hupper : n <= 1157209303635617) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_1078263668072831 : n ≤ 1078263668072831 then
    if h_1039362111643183 : n ≤ 1039362111643183 then
      if h_1021886242023989 : n ≤ 1021886242023989 then
        if h_1013259003993473 : n ≤ 1013259003993473 then
          if h_1007547549088921 : n ≤ 1007547549088921 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04601 n (by omega) (by omega)
          else
            if h_1010399223997321 : n ≤ 1010399223997321 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04602 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04603 n (by omega) (by omega)
        else
          if h_1016126266445221 : n ≤ 1016126266445221 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04604 n (by omega) (by omega)
          else
            if h_1019001794097113 : n ≤ 1019001794097113 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04605 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04606 n (by omega) (by omega)
      else
        if h_1030587872465429 : n ≤ 1030587872465429 then
          if h_1024777777535179 : n ≤ 1024777777535179 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04607 n (by omega) (by omega)
          else
            if h_1027678721194417 : n ≤ 1027678721194417 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04608 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04609 n (by omega) (by omega)
        else
          if h_1033505570006849 : n ≤ 1033505570006849 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04610 n (by omega) (by omega)
          else
            if h_1036431324033407 : n ≤ 1036431324033407 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04611 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04612 n (by omega) (by omega)
    else
      if h_1057141625707681 : n ≤ 1057141625707681 then
        if h_1048215053355653 : n ≤ 1048215053355653 then
          if h_1042304788113079 : n ≤ 1042304788113079 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04613 n (by omega) (by omega)
          else
            if h_1045255697928943 : n ≤ 1045255697928943 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04614 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04615 n (by omega) (by omega)
        else
          if h_1051182805748857 : n ≤ 1051182805748857 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04616 n (by omega) (by omega)
          else
            if h_1054158584001197 : n ≤ 1054158584001197 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04617 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04618 n (by omega) (by omega)
      else
        if h_1066142026779581 : n ≤ 1066142026779581 then
          if h_1060134351442063 : n ≤ 1060134351442063 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04619 n (by omega) (by omega)
          else
            if h_1063133851266337 : n ≤ 1063133851266337 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04620 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04621 n (by omega) (by omega)
        else
          if h_1072185409876363 : n ≤ 1072185409876363 then
            if h_1069159033937003 : n ≤ 1069159033937003 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04622 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04623 n (by omega) (by omega)
          else
            if h_1075220063622437 : n ≤ 1075220063622437 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04624 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04625 n (by omega) (by omega)
  else
    if h_1115462696236457 : n ≤ 1115462696236457 then
      if h_1096705839244607 : n ≤ 1096705839244607 then
        if h_1087444432905221 : n ≤ 1087444432905221 then
          if h_1081314863692187 : n ≤ 1081314863692187 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04626 n (by omega) (by omega)
          else
            if h_1084374384676489 : n ≤ 1084374384676489 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04627 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04628 n (by omega) (by omega)
        else
          if h_1090523043950567 : n ≤ 1090523043950567 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04629 n (by omega) (by omega)
          else
            if h_1093609710435211 : n ≤ 1093609710435211 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04630 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04631 n (by omega) (by omega)
      else
        if h_1106045431864169 : n ≤ 1106045431864169 then
          if h_1099809663264707 : n ≤ 1099809663264707 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04632 n (by omega) (by omega)
          else
            if h_1102923516711673 : n ≤ 1102923516711673 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04633 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04634 n (by omega) (by omega)
        else
          if h_1109175886920631 : n ≤ 1109175886920631 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04635 n (by omega) (by omega)
          else
            if h_1112313767389417 : n ≤ 1112313767389417 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04636 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04637 n (by omega) (by omega)
    else
      if h_1134541678499947 : n ≤ 1134541678499947 then
        if h_1124960060765201 : n ≤ 1124960060765201 then
          if h_1118620219302379 : n ≤ 1118620219302379 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04638 n (by omega) (by omega)
          else
            if h_1121784684351367 : n ≤ 1121784684351367 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04639 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04640 n (by omega) (by omega)
        else
          if h_1128144963423697 : n ≤ 1128144963423697 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04641 n (by omega) (by omega)
          else
            if h_1131339076347521 : n ≤ 1131339076347521 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04642 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04643 n (by omega) (by omega)
      else
        if h_1144202960667071 : n ≤ 1144202960667071 then
          if h_1137753192904291 : n ≤ 1137753192904291 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04644 n (by omega) (by omega)
          else
            if h_1140973770617897 : n ≤ 1140973770617897 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04645 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04646 n (by omega) (by omega)
        else
          if h_1150687649654467 : n ≤ 1150687649654467 then
            if h_1147441186333951 : n ≤ 1147441186333951 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04647 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04648 n (by omega) (by omega)
          else
            if h_1153942368246337 : n ≤ 1153942368246337 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04649 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04650 n (by omega) (by omega)
