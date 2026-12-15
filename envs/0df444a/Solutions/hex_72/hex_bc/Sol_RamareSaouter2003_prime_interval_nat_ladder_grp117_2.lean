-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp117
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:34.834611+00:00
-- url     : https://prove2.me/submissions/e736e0e6-4763-46c2-aae8-553668dff159

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_62.hex_46.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05801
import Theorems.hex_b1.hex_92.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05802
import Theorems.hex_1e.hex_5e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05803
import Theorems.hex_ed.hex_70.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05804
import Theorems.hex_63.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05805
import Theorems.hex_87.hex_94.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05806
import Theorems.hex_3a.hex_48.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05807
import Theorems.hex_e9.hex_ac.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05808
import Theorems.hex_98.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05809
import Theorems.hex_7b.hex_84.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05810
import Theorems.hex_17.hex_76.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05811
import Theorems.hex_e0.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05812
import Theorems.hex_e5.hex_2b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05813
import Theorems.hex_2a.hex_51.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05814
import Theorems.hex_8f.hex_3a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05815
import Theorems.hex_49.hex_37.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05816
import Theorems.hex_ec.hex_32.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05817
import Theorems.hex_7a.hex_bb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05818
import Theorems.hex_e6.hex_46.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05819
import Theorems.hex_dc.hex_5c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05820
import Theorems.hex_e9.hex_20.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05821
import Theorems.hex_db.hex_77.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05822
import Theorems.hex_36.hex_88.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05823
import Theorems.hex_67.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05824
import Theorems.hex_0d.hex_61.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05825
import Theorems.hex_b5.hex_cb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05826
import Theorems.hex_f3.hex_07.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05827
import Theorems.hex_76.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05828
import Theorems.hex_ee.hex_a6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05829
import Theorems.hex_7f.hex_49.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05830
import Theorems.hex_74.hex_d6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05831
import Theorems.hex_a1.hex_a3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05832
import Theorems.hex_3f.hex_6a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05833
import Theorems.hex_de.hex_92.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05834
import Theorems.hex_2a.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05835
import Theorems.hex_a5.hex_83.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05836
import Theorems.hex_7e.hex_5c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05837
import Theorems.hex_63.hex_4a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05838
import Theorems.hex_bf.hex_41.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05839
import Theorems.hex_b4.hex_2b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05840
import Theorems.hex_e0.hex_88.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05841
import Theorems.hex_05.hex_02.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05842
import Theorems.hex_a7.hex_9d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05843
import Theorems.hex_e0.hex_c9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05844
import Theorems.hex_8c.hex_6f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05845
import Theorems.hex_c3.hex_ec.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05846
import Theorems.hex_3e.hex_88.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05847
import Theorems.hex_0a.hex_0b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05848
import Theorems.hex_b1.hex_e3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05849
import Theorems.hex_ec.hex_fe.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05850

theorem solution (n : Nat)
    (hn : 29870561433150253 < n) (hupper : n <= 34405922531916673) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_32058098977593431 : n ≤ 32058098977593431 then
    if h_30901336400127533 : n ≤ 30901336400127533 then
      if h_30381589051841341 : n ≤ 30381589051841341 then
        if h_30124990364974643 : n ≤ 30124990364974643 then
          if h_29955128991772367 : n ≤ 29955128991772367 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05801 n (by omega) (by omega)
          else
            if h_30039939162605971 : n ≤ 30039939162605971 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05802 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05803 n (by omega) (by omega)
        else
          if h_30210279282694103 : n ≤ 30210279282694103 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05804 n (by omega) (by omega)
          else
            if h_30295812708920929 : n ≤ 30295812708920929 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05805 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05806 n (by omega) (by omega)
      else
        if h_30640352088997151 : n ≤ 30640352088997151 then
          if h_30467597307345889 : n ≤ 30467597307345889 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05807 n (by omega) (by omega)
          else
            if h_30553850547507799 : n ≤ 30553850547507799 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05808 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05809 n (by omega) (by omega)
        else
          if h_30727098257234263 : n ≤ 30727098257234263 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05810 n (by omega) (by omega)
          else
            if h_30814095894339301 : n ≤ 30814095894339301 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05811 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05812 n (by omega) (by omega)
    else
      if h_31429967440274903 : n ≤ 31429967440274903 then
        if h_31164527636997089 : n ≤ 31164527636997089 then
          if h_30988818877169479 : n ≤ 30988818877169479 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05813 n (by omega) (by omega)
          else
            if h_31076548060152253 : n ≤ 31076548060152253 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05814 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05815 n (by omega) (by omega)
        else
          if h_31252757107512469 : n ≤ 31252757107512469 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05816 n (by omega) (by omega)
          else
            if h_31341241233363697 : n ≤ 31341241233363697 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05817 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05818 n (by omega) (by omega)
      else
        if h_31697618896059797 : n ≤ 31697618896059797 then
          if h_31518948313853503 : n ≤ 31518948313853503 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05819 n (by omega) (by omega)
          else
            if h_31608157720101101 : n ≤ 31608157720101101 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05820 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05821 n (by omega) (by omega)
        else
          if h_31877338314538687 : n ≤ 31877338314538687 then
            if h_31787351627806799 : n ≤ 31787351627806799 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05822 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05823 n (by omega) (by omega)
          else
            if h_31967589136428773 : n ≤ 31967589136428773 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05824 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05825 n (by omega) (by omega)
  else
    if h_33164367058575397 : n ≤ 33164367058575397 then
      if h_32606549068707017 : n ≤ 32606549068707017 then
        if h_32331159971646593 : n ≤ 32331159971646593 then
          if h_32148864414052367 : n ≤ 32148864414052367 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05826 n (by omega) (by omega)
          else
            if h_32239881694683233 : n ≤ 32239881694683233 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05827 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05828 n (by omega) (by omega)
        else
          if h_32422697297670499 : n ≤ 32422697297670499 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05829 n (by omega) (by omega)
          else
            if h_32514491666667319 : n ≤ 32514491666667319 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05830 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05831 n (by omega) (by omega)
      else
        if h_32884266984811009 : n ≤ 32884266984811009 then
          if h_32698862475071459 : n ≤ 32698862475071459 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05832 n (by omega) (by omega)
          else
            if h_32791428407236319 : n ≤ 32791428407236319 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05833 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05834 n (by omega) (by omega)
        else
          if h_32977367917672609 : n ≤ 32977367917672609 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05835 n (by omega) (by omega)
          else
            if h_33070735748978353 : n ≤ 33070735748978353 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05836 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05837 n (by omega) (by omega)
    else
      if h_33731734106410013 : n ≤ 33731734106410013 then
        if h_33446851404033047 : n ≤ 33446851404033047 then
          if h_33258262760598163 : n ≤ 33258262760598163 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05838 n (by omega) (by omega)
          else
            if h_33352422316816157 : n ≤ 33352422316816157 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05839 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05840 n (by omega) (by omega)
        else
          if h_33541544746050703 : n ≤ 33541544746050703 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05841 n (by omega) (by omega)
          else
            if h_33636503991759157 : n ≤ 33636503991759157 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05842 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05843 n (by omega) (by omega)
      else
        if h_34019041136847017 : n ≤ 34019041136847017 then
          if h_33827236801828321 : n ≤ 33827236801828321 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05844 n (by omega) (by omega)
          else
            if h_33923004883393303 : n ≤ 33923004883393303 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05845 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05846 n (by omega) (by omega)
        else
          if h_34211938536401503 : n ≤ 34211938536401503 then
            if h_34115358321449737 : n ≤ 34115358321449737 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05847 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05848 n (by omega) (by omega)
          else
            if h_34308790490395439 : n ≤ 34308790490395439 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05849 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05850 n (by omega) (by omega)
