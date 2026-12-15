-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp055
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:08.273763+00:00
-- url     : https://prove2.me/submissions/99435a89-c521-4d1b-af3d-f878f39dd1ce

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_2d.hex_f8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02701
import Theorems.hex_ba.hex_62.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02702
import Theorems.hex_cf.hex_69.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02703
import Theorems.hex_fc.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02704
import Theorems.hex_14.hex_f9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02705
import Theorems.hex_29.hex_24.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02706
import Theorems.hex_43.hex_21.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02707
import Theorems.hex_1a.hex_d7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02708
import Theorems.hex_4b.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02709
import Theorems.hex_73.hex_5e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02710
import Theorems.hex_32.hex_be.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02711
import Theorems.hex_5c.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02712
import Theorems.hex_87.hex_a0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02713
import Theorems.hex_91.hex_71.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02714
import Theorems.hex_69.hex_37.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02715
import Theorems.hex_7c.hex_cb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02716
import Theorems.hex_6a.hex_6f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02717
import Theorems.hex_f2.hex_fb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02718
import Theorems.hex_21.hex_ca.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02719
import Theorems.hex_91.hex_f1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02720
import Theorems.hex_c2.hex_22.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02721
import Theorems.hex_74.hex_2e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02722
import Theorems.hex_dc.hex_cc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02723
import Theorems.hex_ec.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02724
import Theorems.hex_9c.hex_b0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02725
import Theorems.hex_d1.hex_30.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02726
import Theorems.hex_9f.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02727
import Theorems.hex_b1.hex_38.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02728
import Theorems.hex_fe.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02729
import Theorems.hex_c9.hex_a0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02730
import Theorems.hex_69.hex_32.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02731
import Theorems.hex_cd.hex_b1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02732
import Theorems.hex_6b.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02733
import Theorems.hex_dd.hex_58.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02734
import Theorems.hex_33.hex_77.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02735
import Theorems.hex_5d.hex_64.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02736
import Theorems.hex_ee.hex_2d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02737
import Theorems.hex_02.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02738
import Theorems.hex_8f.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02739
import Theorems.hex_ec.hex_21.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02740
import Theorems.hex_87.hex_53.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02741
import Theorems.hex_2d.hex_98.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02742
import Theorems.hex_85.hex_e1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02743
import Theorems.hex_3d.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02744
import Theorems.hex_a0.hex_9a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02745
import Theorems.hex_57.hex_42.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02746
import Theorems.hex_a6.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02747
import Theorems.hex_89.hex_8a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02748
import Theorems.hex_23.hex_47.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02749
import Theorems.hex_b3.hex_b3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02750

theorem solution (n : Nat)
    (hn : 7228992803521 < n) (hupper : n <= 8179930630579) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_7689776307847 : n ≤ 7689776307847 then
    if h_7446617235679 : n ≤ 7446617235679 then
      if h_7336998187633 : n ≤ 7336998187633 then
        if h_7282795280567 : n ≤ 7282795280567 then
          if h_7246882653389 : n ≤ 7246882653389 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02701 n (by omega) (by omega)
          else
            if h_7264816775897 : n ≤ 7264816775897 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02702 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02703 n (by omega) (by omega)
        else
          if h_7300818277211 : n ≤ 7300818277211 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02704 n (by omega) (by omega)
          else
            if h_7318885876111 : n ≤ 7318885876111 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02705 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02706 n (by omega) (by omega)
      else
        if h_7391604505247 : n ≤ 7391604505247 then
          if h_7355155322321 : n ≤ 7355155322321 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02707 n (by omega) (by omega)
          else
            if h_7373357391121 : n ≤ 7373357391121 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02708 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02709 n (by omega) (by omega)
        else
          if h_7409896776179 : n ≤ 7409896776179 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02710 n (by omega) (by omega)
          else
            if h_7428234315673 : n ≤ 7428234315673 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02711 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02712 n (by omega) (by omega)
    else
      if h_7557874056277 : n ≤ 7557874056277 then
        if h_7502039403493 : n ≤ 7502039403493 then
          if h_7465045648589 : n ≤ 7465045648589 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02713 n (by omega) (by omega)
          else
            if h_7483519666813 : n ≤ 7483519666813 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02714 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02715 n (by omega) (by omega)
        else
          if h_7520604971669 : n ≤ 7520604971669 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02716 n (by omega) (by omega)
          else
            if h_7539216484741 : n ≤ 7539216484741 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02717 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02718 n (by omega) (by omega)
      else
        if h_7614124263617 : n ≤ 7614124263617 then
          if h_7576577800291 : n ≤ 7576577800291 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02719 n (by omega) (by omega)
          else
            if h_7595327831177 : n ≤ 7595327831177 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02720 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02721 n (by omega) (by omega)
        else
          if h_7651856792033 : n ≤ 7651856792033 then
            if h_7632967212067 : n ≤ 7632967212067 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02722 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02723 n (by omega) (by omega)
          else
            if h_7670793118733 : n ≤ 7670793118733 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02724 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02725 n (by omega) (by omega)
  else
    if h_7921272346717 : n ≤ 7921272346717 then
      if h_7804666067183 : n ≤ 7804666067183 then
        if h_7747008210493 : n ≤ 7747008210493 then
          if h_7708806475283 : n ≤ 7708806475283 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02726 n (by omega) (by omega)
          else
            if h_7727883737237 : n ≤ 7727883737237 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02727 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02728 n (by omega) (by omega)
        else
          if h_7766180011853 : n ≤ 7766180011853 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02729 n (by omega) (by omega)
          else
            if h_7785399258181 : n ≤ 7785399258181 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02730 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02731 n (by omega) (by omega)
      else
        if h_7862753047997 : n ≤ 7862753047997 then
          if h_7823980556473 : n ≤ 7823980556473 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02732 n (by omega) (by omega)
          else
            if h_7843342844011 : n ≤ 7843342844011 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02733 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02734 n (by omega) (by omega)
        else
          if h_7882211287283 : n ≤ 7882211287283 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02735 n (by omega) (by omega)
          else
            if h_7901717680391 : n ≤ 7901717680391 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02736 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02737 n (by omega) (by omega)
    else
      if h_8039620792331 : n ≤ 8039620792331 then
        if h_7980227180999 : n ≤ 7980227180999 then
          if h_7940875405657 : n ≤ 7940875405657 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02738 n (by omega) (by omega)
          else
            if h_7960526977049 : n ≤ 7960526977049 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02739 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02740 n (by omega) (by omega)
        else
          if h_7999976137771 : n ≤ 7999976137771 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02741 n (by omega) (by omega)
          else
            if h_8019773967839 : n ≤ 8019773967839 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02742 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02743 n (by omega) (by omega)
      else
        if h_8099456446451 : n ≤ 8099456446451 then
          if h_8059516732511 : n ≤ 8059516732511 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02744 n (by omega) (by omega)
          else
            if h_8079461909899 : n ≤ 8079461909899 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02745 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02746 n (by omega) (by omega)
        else
          if h_8139594085577 : n ≤ 8139594085577 then
            if h_8119500464197 : n ≤ 8119500464197 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02747 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02748 n (by omega) (by omega)
          else
            if h_8159737433389 : n ≤ 8159737433389 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02749 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02750 n (by omega) (by omega)
