-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp154
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:01.835058+00:00
-- url     : https://prove2.me/submissions/9e44d83b-c6e3-45b2-8b0f-f62940fbab6e

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_9f.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07640
import Theorems.hex_a7.hex_d4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07641
import Theorems.hex_1e.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07642
import Theorems.hex_86.hex_5e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07643
import Theorems.hex_fe.hex_c4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07644
import Theorems.hex_e0.hex_8e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07645
import Theorems.hex_a7.hex_d5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07646
import Theorems.hex_75.hex_d1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07647
import Theorems.hex_c4.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07648
import Theorems.hex_15.hex_cb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07649
import Theorems.hex_41.hex_a7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07650
import Theorems.hex_09.hex_7b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07651
import Theorems.hex_17.hex_b7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07652
import Theorems.hex_6a.hex_27.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07653
import Theorems.hex_9c.hex_79.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07654
import Theorems.hex_65.hex_34.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07655
import Theorems.hex_57.hex_45.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07656
import Theorems.hex_8e.hex_9a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07657
import Theorems.hex_af.hex_ab.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07658
import Theorems.hex_e8.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07659
import Theorems.hex_6d.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07660
import Theorems.hex_d8.hex_ab.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07661
import Theorems.hex_c6.hex_ad.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07662
import Theorems.hex_06.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07663
import Theorems.hex_0d.hex_36.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07664
import Theorems.hex_bd.hex_b9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07665
import Theorems.hex_48.hex_db.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07666
import Theorems.hex_ac.hex_31.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07667
import Theorems.hex_7a.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07668
import Theorems.hex_c0.hex_e5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07669
import Theorems.hex_40.hex_ab.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07670
import Theorems.hex_a0.hex_ca.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07671
import Theorems.hex_55.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07672
import Theorems.hex_1b.hex_d0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07673
import Theorems.hex_e6.hex_9e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07674
import Theorems.hex_85.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07675
import Theorems.hex_9b.hex_cf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07676
import Theorems.hex_5e.hex_d8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07677
import Theorems.hex_ad.hex_11.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07678
import Theorems.hex_71.hex_b3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07679
import Theorems.hex_5d.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07680
import Theorems.hex_e0.hex_6f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07681
import Theorems.hex_b5.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07682
import Theorems.hex_78.hex_da.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07683
import Theorems.hex_1e.hex_0e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07684
import Theorems.hex_58.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07685
import Theorems.hex_3f.hex_8a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07686
import Theorems.hex_a7.hex_73.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07687
import Theorems.hex_c7.hex_61.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07688

theorem solution (n : Nat)
    (hn : 5410770793340726459 < n) (hupper : n <= 6214769977508183639) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_5790661989956173823 : n ≤ 5790661989956173823 then
    if h_5597494635027639439 : n ≤ 5597494635027639439 then
      if h_5503340860079090953 : n ≤ 5503340860079090953 then
        if h_5456859529383472241 : n ≤ 5456859529383472241 then
          if h_5426090321226919237 : n ≤ 5426090321226919237 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07640 n (by omega) (by omega)
          else
            if h_5441453208783374407 : n ≤ 5441453208783374407 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07641 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07642 n (by omega) (by omega)
        else
          if h_5472309487397741971 : n ≤ 5472309487397741971 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07643 n (by omega) (by omega)
          else
            if h_5487803217648719371 : n ≤ 5487803217648719371 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07644 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07645 n (by omega) (by omega)
      else
        if h_5550218032737953017 : n ≤ 5550218032737953017 then
          if h_5518922451220987859 : n ≤ 5518922451220987859 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07646 n (by omega) (by omega)
          else
            if h_5534548075343490037 : n ≤ 5534548075343490037 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07647 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07648 n (by omega) (by omega)
        else
          if h_5565932374913754817 : n ≤ 5565932374913754817 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07649 n (by omega) (by omega)
          else
            if h_5581691168592740059 : n ≤ 5581691168592740059 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07650 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07651 n (by omega) (by omega)
    else
      if h_5693259052390635073 : n ≤ 5693259052390635073 then
        if h_5645173779471458621 : n ≤ 5645173779471458621 then
          if h_5613342750797070847 : n ≤ 5613342750797070847 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07652 n (by omega) (by omega)
          else
            if h_5629235705471458243 : n ≤ 5629235705471458243 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07653 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07654 n (by omega) (by omega)
        else
          if h_5661156873509832251 : n ≤ 5661156873509832251 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07655 n (by omega) (by omega)
          else
            if h_5677185269036510611 : n ≤ 5677185269036510611 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07656 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07657 n (by omega) (by omega)
      else
        if h_5741753848356002297 : n ≤ 5741753848356002297 then
          if h_5709378229111569787 : n ≤ 5709378229111569787 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07658 n (by omega) (by omega)
          else
            if h_5725543116213469181 : n ≤ 5725543116213469181 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07659 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07660 n (by omega) (by omega)
        else
          if h_5758010470240049663 : n ≤ 5758010470240049663 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07661 n (by omega) (by omega)
          else
            if h_5774313151418744533 : n ≤ 5774313151418744533 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07662 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07663 n (by omega) (by omega)
  else
    if h_5990494422654211727 : n ≤ 5990494422654211727 then
      if h_5889731169477472817 : n ≤ 5889731169477472817 then
        if h_5839986563494344067 : n ≤ 5839986563494344067 then
          if h_5807056933924632637 : n ≤ 5807056933924632637 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07664 n (by omega) (by omega)
          else
            if h_5823498486697978451 : n ≤ 5823498486697978451 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07665 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07666 n (by omega) (by omega)
        else
          if h_5856521088664858219 : n ≤ 5856521088664858219 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07667 n (by omega) (by omega)
          else
            if h_5873102640938620289 : n ≤ 5873102640938620289 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07668 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07669 n (by omega) (by omega)
      else
        if h_5939899142126539229 : n ≤ 5939899142126539229 then
          if h_5906406584103858421 : n ≤ 5906406584103858421 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07670 n (by omega) (by omega)
          else
            if h_5923129437320587693 : n ≤ 5923129437320587693 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07671 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07672 n (by omega) (by omega)
        else
          if h_5956716696091583927 : n ≤ 5956716696091583927 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07673 n (by omega) (by omega)
          else
            if h_5973581584821129857 : n ≤ 5973581584821129857 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07674 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07675 n (by omega) (by omega)
    else
      if h_6092982654733328491 : n ≤ 6092982654733328491 then
        if h_6041521287476029909 : n ≤ 6041521287476029909 then
          if h_6007455350594932937 : n ≤ 6007455350594932937 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07676 n (by omega) (by omega)
          else
            if h_6024464205932116069 : n ≤ 6024464205932116069 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07677 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07678 n (by omega) (by omega)
        else
          if h_6058626519678060037 : n ≤ 6058626519678060037 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07679 n (by omega) (by omega)
          else
            if h_6075780330358634219 : n ≤ 6075780330358634219 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07680 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07681 n (by omega) (by omega)
      else
        if h_6144882290382218521 : n ≤ 6144882290382218521 then
          if h_6110233615516364977 : n ≤ 6110233615516364977 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07682 n (by omega) (by omega)
          else
            if h_6127533444551862997 : n ≤ 6127533444551862997 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07683 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07684 n (by omega) (by omega)
        else
          if h_6179727253866713303 : n ≤ 6179727253866713303 then
            if h_6162280027951160611 : n ≤ 6162280027951160611 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07685 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07686 n (by omega) (by omega)
          else
            if h_6197223804011033149 : n ≤ 6197223804011033149 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07687 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07688 n (by omega) (by omega)
