-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp057
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:07.86986+00:00
-- url     : https://prove2.me/submissions/4266d614-bec9-4f78-90b2-902a7524894f

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_f7.hex_79.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02801
import Theorems.hex_27.hex_9e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02802
import Theorems.hex_93.hex_0e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02803
import Theorems.hex_c2.hex_76.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02804
import Theorems.hex_97.hex_c7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02805
import Theorems.hex_01.hex_d9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02806
import Theorems.hex_41.hex_a0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02807
import Theorems.hex_f0.hex_03.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02808
import Theorems.hex_2d.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02809
import Theorems.hex_56.hex_d3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02810
import Theorems.hex_a8.hex_81.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02811
import Theorems.hex_7f.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02812
import Theorems.hex_45.hex_73.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02813
import Theorems.hex_47.hex_a3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02814
import Theorems.hex_75.hex_20.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02815
import Theorems.hex_38.hex_9e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02816
import Theorems.hex_b8.hex_c3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02817
import Theorems.hex_9f.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02818
import Theorems.hex_8f.hex_07.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02819
import Theorems.hex_f0.hex_ab.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02820
import Theorems.hex_b3.hex_22.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02821
import Theorems.hex_b8.hex_e3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02822
import Theorems.hex_63.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02823
import Theorems.hex_aa.hex_63.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02824
import Theorems.hex_eb.hex_e9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02825
import Theorems.hex_62.hex_4c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02826
import Theorems.hex_5e.hex_87.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02827
import Theorems.hex_c4.hex_df.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02828
import Theorems.hex_a5.hex_90.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02829
import Theorems.hex_ba.hex_90.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02830
import Theorems.hex_f1.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02831
import Theorems.hex_ec.hex_e3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02832
import Theorems.hex_7c.hex_9e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02833
import Theorems.hex_dd.hex_45.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02834
import Theorems.hex_47.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02835
import Theorems.hex_c0.hex_34.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02836
import Theorems.hex_b3.hex_dd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02837
import Theorems.hex_26.hex_a6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02838
import Theorems.hex_60.hex_af.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02839
import Theorems.hex_1c.hex_27.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02840
import Theorems.hex_f0.hex_f8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02841
import Theorems.hex_24.hex_0a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02842
import Theorems.hex_e2.hex_45.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02843
import Theorems.hex_28.hex_0f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02844
import Theorems.hex_50.hex_ff.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02845
import Theorems.hex_62.hex_f4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02846
import Theorems.hex_74.hex_25.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02847
import Theorems.hex_1b.hex_8e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02848
import Theorems.hex_a6.hex_a2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02849
import Theorems.hex_cc.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02850

theorem solution (n : Nat)
    (hn : 9255959571041 < n) (hupper : n <= 10473534734783) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_9845944041601 : n ≤ 9845944041601 then
    if h_9534604605301 : n ≤ 9534604605301 then
      if h_9394249025479 : n ≤ 9394249025479 then
        if h_9324847943963 : n ≤ 9324847943963 then
          if h_9278865628801 : n ≤ 9278865628801 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02801 n (by omega) (by omega)
          else
            if h_9301828373029 : n ≤ 9301828373029 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02802 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02803 n (by omega) (by omega)
        else
          if h_9347924482367 : n ≤ 9347924482367 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02804 n (by omega) (by omega)
          else
            if h_9371058129073 : n ≤ 9371058129073 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02805 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02806 n (by omega) (by omega)
      else
        if h_9464166631177 : n ≤ 9464166631177 then
          if h_9417497313163 : n ≤ 9417497313163 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02807 n (by omega) (by omega)
          else
            if h_9440803134277 : n ≤ 9440803134277 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02808 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02809 n (by omega) (by omega)
        else
          if h_9487587946481 : n ≤ 9487587946481 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02810 n (by omega) (by omega)
          else
            if h_9511067223353 : n ≤ 9511067223353 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02811 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02812 n (by omega) (by omega)
    else
      if h_9677057179441 : n ≤ 9677057179441 then
        if h_9605566820653 : n ≤ 9605566820653 then
          if h_9558200236069 : n ≤ 9558200236069 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02813 n (by omega) (by omega)
          else
            if h_9581854259633 : n ≤ 9581854259633 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02814 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02815 n (by omega) (by omega)
        else
          if h_9629338064201 : n ≤ 9629338064201 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02816 n (by omega) (by omega)
          else
            if h_9653168135207 : n ≤ 9653168135207 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02817 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02818 n (by omega) (by omega)
      else
        if h_9749079612061 : n ≤ 9749079612061 then
          if h_9701005342663 : n ≤ 9701005342663 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02819 n (by omega) (by omega)
          else
            if h_9725012771351 : n ≤ 9725012771351 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02820 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02821 n (by omega) (by omega)
        else
          if h_9797392118141 : n ≤ 9797392118141 then
            if h_9773206011871 : n ≤ 9773206011871 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02822 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02823 n (by omega) (by omega)
          else
            if h_9821638078687 : n ≤ 9821638078687 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02824 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02825 n (by omega) (by omega)
  else
    if h_10142350199363 : n ≤ 10142350199363 then
      if h_9993048209293 : n ≤ 9993048209293 then
        if h_9919223430943 : n ≤ 9919223430943 then
          if h_9870310155109 : n ≤ 9870310155109 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02826 n (by omega) (by omega)
          else
            if h_9894736568557 : n ≤ 9894736568557 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02827 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02828 n (by omega) (by omega)
        else
          if h_9943770891833 : n ≤ 9943770891833 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02829 n (by omega) (by omega)
          else
            if h_9968379101201 : n ≤ 9968379101201 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02830 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02831 n (by omega) (by omega)
      else
        if h_10067422435613 : n ≤ 10067422435613 then
          if h_10017778367029 : n ≤ 10017778367029 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02832 n (by omega) (by omega)
          else
            if h_10042569725249 : n ≤ 10042569725249 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02833 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02834 n (by omega) (by omega)
        else
          if h_10092336649909 : n ≤ 10092336649909 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02835 n (by omega) (by omega)
          else
            if h_10117312520257 : n ≤ 10117312520257 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02836 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02837 n (by omega) (by omega)
    else
      if h_10293882848593 : n ≤ 10293882848593 then
        if h_10217835620287 : n ≤ 10217835620287 then
          if h_10167449840161 : n ≤ 10167449840161 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02838 n (by omega) (by omega)
          else
            if h_10192611595931 : n ≤ 10192611595931 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02839 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02840 n (by omega) (by omega)
        else
          if h_10243122067499 : n ≤ 10243122067499 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02841 n (by omega) (by omega)
          else
            if h_10268471092073 : n ≤ 10268471092073 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02842 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02843 n (by omega) (by omega)
      else
        if h_10370496065947 : n ≤ 10370496065947 then
          if h_10319357492687 : n ≤ 10319357492687 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02844 n (by omega) (by omega)
          else
            if h_10344895179791 : n ≤ 10344895179791 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02845 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02846 n (by omega) (by omega)
        else
          if h_10421888061367 : n ≤ 10421888061367 then
            if h_10396160307571 : n ≤ 10396160307571 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02847 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02848 n (by omega) (by omega)
          else
            if h_10447679484601 : n ≤ 10447679484601 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02849 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02850 n (by omega) (by omega)
