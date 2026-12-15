-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp077
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:13:33.208071+00:00
-- url     : https://prove2.me/submissions/5a198ef3-7217-4f45-993f-7368c73ced46

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_9b.hex_11.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03801
import Theorems.hex_ed.hex_66.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03802
import Theorems.hex_1d.hex_8b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03803
import Theorems.hex_0b.hex_eb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03804
import Theorems.hex_78.hex_7e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03805
import Theorems.hex_0b.hex_83.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03806
import Theorems.hex_f9.hex_8d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03807
import Theorems.hex_f8.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03808
import Theorems.hex_17.hex_ba.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03809
import Theorems.hex_7f.hex_82.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03810
import Theorems.hex_38.hex_6e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03811
import Theorems.hex_13.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03812
import Theorems.hex_01.hex_5e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03813
import Theorems.hex_7a.hex_ed.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03814
import Theorems.hex_d7.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03815
import Theorems.hex_d3.hex_7d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03816
import Theorems.hex_04.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03817
import Theorems.hex_d3.hex_27.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03818
import Theorems.hex_d0.hex_bc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03819
import Theorems.hex_67.hex_af.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03820
import Theorems.hex_26.hex_f9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03821
import Theorems.hex_ac.hex_fc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03822
import Theorems.hex_5d.hex_65.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03823
import Theorems.hex_76.hex_2c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03824
import Theorems.hex_5e.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03825
import Theorems.hex_ee.hex_e5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03826
import Theorems.hex_01.hex_76.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03827
import Theorems.hex_d6.hex_d4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03828
import Theorems.hex_6b.hex_71.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03829
import Theorems.hex_36.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03830
import Theorems.hex_40.hex_ed.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03831
import Theorems.hex_81.hex_68.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03832
import Theorems.hex_fc.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03833
import Theorems.hex_63.hex_69.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03834
import Theorems.hex_00.hex_c4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03835
import Theorems.hex_d5.hex_55.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03836
import Theorems.hex_92.hex_08.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03837
import Theorems.hex_59.hex_af.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03838
import Theorems.hex_be.hex_ef.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03839
import Theorems.hex_65.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03840
import Theorems.hex_01.hex_f8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03841
import Theorems.hex_92.hex_dd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03842
import Theorems.hex_36.hex_81.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03843
import Theorems.hex_5b.hex_f4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03844
import Theorems.hex_8a.hex_cc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03845
import Theorems.hex_52.hex_51.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03846
import Theorems.hex_56.hex_0c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03847
import Theorems.hex_f6.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03848
import Theorems.hex_e9.hex_a9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03849
import Theorems.hex_7b.hex_7b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03850

theorem solution (n : Nat)
    (hn : 109611978750817 < n) (hupper : n <= 124030886084041) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_116598760069697 : n ≤ 116598760069697 then
    if h_112911780722833 : n ≤ 112911780722833 then
      if h_111249645884233 : n ≤ 111249645884233 then
        if h_110427776490793 : n ≤ 110427776490793 then
          if h_109883239478329 : n ≤ 109883239478329 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03801 n (by omega) (by omega)
          else
            if h_110155171504537 : n ≤ 110155171504537 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03802 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03803 n (by omega) (by omega)
        else
          if h_110701056102383 : n ≤ 110701056102383 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03804 n (by omega) (by omega)
          else
            if h_110975012009021 : n ≤ 110975012009021 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03805 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03806 n (by omega) (by omega)
      else
        if h_112077632119837 : n ≤ 112077632119837 then
          if h_111524959405789 : n ≤ 111524959405789 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03807 n (by omega) (by omega)
          else
            if h_111800954255537 : n ≤ 111800954255537 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03808 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03809 n (by omega) (by omega)
        else
          if h_112354994688941 : n ≤ 112354994688941 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03810 n (by omega) (by omega)
          else
            if h_112633043656759 : n ≤ 112633043656759 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03811 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03812 n (by omega) (by omega)
    else
      if h_114598748829157 : n ≤ 114598748829157 then
        if h_113752137557749 : n ≤ 113752137557749 then
          if h_113191207589641 : n ≤ 113191207589641 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03813 n (by omega) (by omega)
          else
            if h_113471325964141 : n ≤ 113471325964141 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03814 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03815 n (by omega) (by omega)
        else
          if h_114033644085733 : n ≤ 114033644085733 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03816 n (by omega) (by omega)
          else
            if h_114315847268123 : n ≤ 114315847268123 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03817 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03818 n (by omega) (by omega)
      else
        if h_115451661087209 : n ≤ 115451661087209 then
          if h_114882350496917 : n ≤ 114882350496917 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03819 n (by omega) (by omega)
          else
            if h_115166654004001 : n ≤ 115166654004001 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03820 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03821 n (by omega) (by omega)
        else
          if h_116023792951043 : n ≤ 116023792951043 then
            if h_115737373487737 : n ≤ 115737373487737 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03822 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03823 n (by omega) (by omega)
          else
            if h_116310921226957 : n ≤ 116310921226957 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03824 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03825 n (by omega) (by omega)
  else
    if h_120108894845663 : n ≤ 120108894845663 then
      if h_118340813806337 : n ≤ 118340813806337 then
        if h_117466557604547 : n ≤ 117466557604547 then
          if h_116887311237601 : n ≤ 116887311237601 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03826 n (by omega) (by omega)
          else
            if h_117176576493433 : n ≤ 117176576493433 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03827 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03828 n (by omega) (by omega)
        else
          if h_117757256342417 : n ≤ 117757256342417 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03829 n (by omega) (by omega)
          else
            if h_118048674482831 : n ≤ 118048674482831 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03830 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03831 n (by omega) (by omega)
      else
        if h_119221576744289 : n ≤ 119221576744289 then
          if h_118633676097653 : n ≤ 118633676097653 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03832 n (by omega) (by omega)
          else
            if h_118927263145813 : n ≤ 118927263145813 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03833 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03834 n (by omega) (by omega)
        else
          if h_119516618691487 : n ≤ 119516618691487 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03835 n (by omega) (by omega)
          else
            if h_119812390789633 : n ≤ 119812390789633 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03836 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03837 n (by omega) (by omega)
    else
      if h_121903392050807 : n ≤ 121903392050807 then
        if h_121002816897659 : n ≤ 121002816897659 then
          if h_120406132670977 : n ≤ 120406132670977 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03838 n (by omega) (by omega)
          else
            if h_120704106081511 : n ≤ 120704106081511 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03839 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03840 n (by omega) (by omega)
        else
          if h_121302266944223 : n ≤ 121302266944223 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03841 n (by omega) (by omega)
          else
            if h_121602458050609 : n ≤ 121602458050609 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03842 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03843 n (by omega) (by omega)
      else
        if h_122810669821589 : n ≤ 122810669821589 then
          if h_122205070783241 : n ≤ 122205070783241 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03844 n (by omega) (by omega)
          else
            if h_122507496090961 : n ≤ 122507496090961 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03845 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03846 n (by omega) (by omega)
        else
          if h_123419269964407 : n ≤ 123419269964407 then
            if h_123114593827213 : n ≤ 123114593827213 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03847 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03848 n (by omega) (by omega)
          else
            if h_123724700094799 : n ≤ 123724700094799 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03849 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03850 n (by omega) (by omega)
