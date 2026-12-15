-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp137
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:20.172716+00:00
-- url     : https://prove2.me/submissions/ee17e7bd-cc2d-4acf-a24c-9ef7649587b9

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_69.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06801
import Theorems.hex_1f.hex_bb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06802
import Theorems.hex_aa.hex_b5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06803
import Theorems.hex_e4.hex_eb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06804
import Theorems.hex_93.hex_52.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06805
import Theorems.hex_79.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06806
import Theorems.hex_e9.hex_63.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06807
import Theorems.hex_66.hex_45.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06808
import Theorems.hex_31.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06809
import Theorems.hex_ac.hex_dc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06810
import Theorems.hex_ec.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06811
import Theorems.hex_a1.hex_e1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06812
import Theorems.hex_52.hex_e5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06813
import Theorems.hex_42.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06814
import Theorems.hex_4e.hex_2d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06815
import Theorems.hex_ca.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06816
import Theorems.hex_a1.hex_1a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06817
import Theorems.hex_b5.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06818
import Theorems.hex_e7.hex_52.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06819
import Theorems.hex_ff.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06820
import Theorems.hex_43.hex_2f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06821
import Theorems.hex_1f.hex_2f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06822
import Theorems.hex_ff.hex_af.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06823
import Theorems.hex_26.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06824
import Theorems.hex_58.hex_e5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06825
import Theorems.hex_63.hex_a1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06826
import Theorems.hex_e3.hex_b5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06827
import Theorems.hex_e9.hex_61.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06828
import Theorems.hex_9d.hex_e9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06829
import Theorems.hex_74.hex_7c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06830
import Theorems.hex_41.hex_0a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06831
import Theorems.hex_ed.hex_20.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06832
import Theorems.hex_5a.hex_93.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06833
import Theorems.hex_33.hex_3b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06834
import Theorems.hex_d2.hex_6a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06835
import Theorems.hex_a1.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06836
import Theorems.hex_66.hex_3e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06837
import Theorems.hex_f4.hex_87.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06838
import Theorems.hex_f9.hex_2b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06839
import Theorems.hex_aa.hex_1e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06840
import Theorems.hex_e1.hex_51.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06841
import Theorems.hex_4b.hex_db.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06842
import Theorems.hex_57.hex_7d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06843
import Theorems.hex_28.hex_7b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06844
import Theorems.hex_71.hex_a7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06845
import Theorems.hex_06.hex_d1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06846
import Theorems.hex_7d.hex_15.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06847
import Theorems.hex_2b.hex_ca.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06848
import Theorems.hex_69.hex_12.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06849
import Theorems.hex_b7.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06850

theorem solution (n : Nat)
    (hn : 504749525047989457 < n) (hupper : n <= 581391753836179799) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_541717085942114353 : n ≤ 541717085942114353 then
    if h_522168026299383017 : n ≤ 522168026299383017 then
      if h_513384870444586841 : n ≤ 513384870444586841 then
        if h_509048857863303761 : n ≤ 509048857863303761 then
          if h_506178541172651681 : n ≤ 506178541172651681 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06801 n (by omega) (by omega)
          else
            if h_507611676296360123 : n ≤ 507611676296360123 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06802 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06803 n (by omega) (by omega)
        else
          if h_510490111678116083 : n ≤ 510490111678116083 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06804 n (by omega) (by omega)
          else
            if h_511935446325754537 : n ≤ 511935446325754537 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06805 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06806 n (by omega) (by omega)
      else
        if h_517757836053573889 : n ≤ 517757836053573889 then
          if h_514838401506273989 : n ≤ 514838401506273989 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06807 n (by omega) (by omega)
          else
            if h_516296047998219947 : n ≤ 516296047998219947 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06808 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06809 n (by omega) (by omega)
        else
          if h_519223754210268439 : n ≤ 519223754210268439 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06810 n (by omega) (by omega)
          else
            if h_520693828689344143 : n ≤ 520693828689344143 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06811 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06812 n (by omega) (by omega)
    else
      if h_531101498307770119 : n ≤ 531101498307770119 then
        if h_526615814842591601 : n ≤ 526615814842591601 then
          if h_523646433864902459 : n ≤ 523646433864902459 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06813 n (by omega) (by omega)
          else
            if h_525129018399715363 : n ≤ 525129018399715363 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06814 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06815 n (by omega) (by omega)
        else
          if h_528106813279256929 : n ≤ 528106813279256929 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06816 n (by omega) (by omega)
          else
            if h_529602038606566787 : n ≤ 529602038606566787 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06817 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06818 n (by omega) (by omega)
      else
        if h_535625334704259043 : n ≤ 535625334704259043 then
          if h_532605181161937277 : n ≤ 532605181161937277 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06819 n (by omega) (by omega)
          else
            if h_534113113246145333 : n ≤ 534113113246145333 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06820 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06821 n (by omega) (by omega)
        else
          if h_538662647776674767 : n ≤ 538662647776674767 then
            if h_537141854425573307 : n ≤ 537141854425573307 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06822 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06823 n (by omega) (by omega)
          else
            if h_540187746002411341 : n ≤ 540187746002411341 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06824 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06825 n (by omega) (by omega)
  else
    if h_560411142346516151 : n ≤ 560411142346516151 then
      if h_550984981137010837 : n ≤ 550984981137010837 then
        if h_546331367909724181 : n ≤ 546331367909724181 then
          if h_543250826947293193 : n ≤ 543250826947293193 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06826 n (by omega) (by omega)
          else
            if h_544788916387855417 : n ≤ 544788916387855417 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06827 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06828 n (by omega) (by omega)
        else
          if h_547878199924372063 : n ≤ 547878199924372063 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06829 n (by omega) (by omega)
          else
            if h_549429382894014737 : n ≤ 549429382894014737 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06830 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06831 n (by omega) (by omega)
      else
        if h_555677971832179769 : n ≤ 555677971832179769 then
          if h_552544917674506591 : n ≤ 552544917674506591 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06832 n (by omega) (by omega)
          else
            if h_554109291012874801 : n ≤ 554109291012874801 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06833 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06834 n (by omega) (by omega)
        else
          if h_557251264874913359 : n ≤ 557251264874913359 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06835 n (by omega) (by omega)
          else
            if h_558828967859616967 : n ≤ 558828967859616967 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06836 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06837 n (by omega) (by omega)
    else
      if h_569998699399061873 : n ≤ 569998699399061873 then
        if h_565184513738336399 : n ≤ 565184513738336399 then
          if h_561997734933748709 : n ≤ 561997734933748709 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06838 n (by omega) (by omega)
          else
            if h_563588828473782263 : n ≤ 563588828473782263 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06839 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06840 n (by omega) (by omega)
        else
          if h_566784692145337181 : n ≤ 566784692145337181 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06841 n (by omega) (by omega)
          else
            if h_568389427558094309 : n ≤ 568389427558094309 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06842 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06843 n (by omega) (by omega)
      else
        if h_574853752936401559 : n ≤ 574853752936401559 then
          if h_571612508335310437 : n ≤ 571612508335310437 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06844 n (by omega) (by omega)
          else
            if h_573230776014145313 : n ≤ 573230776014145313 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06845 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06846 n (by omega) (by omega)
        else
          if h_578113516096686979 : n ≤ 578113516096686979 then
            if h_576481330687979683 : n ≤ 576481330687979683 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06847 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06848 n (by omega) (by omega)
          else
            if h_579750332817024143 : n ≤ 579750332817024143 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06849 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06850 n (by omega) (by omega)
