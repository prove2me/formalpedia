-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp157
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:01.369671+00:00
-- url     : https://prove2.me/submissions/fdb2ed04-f732-4d3b-91bf-96a0efd60ed7

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_ab.hex_a5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07787
import Theorems.hex_9b.hex_ea.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07788
import Theorems.hex_e1.hex_55.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07789
import Theorems.hex_04.hex_8f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07790
import Theorems.hex_11.hex_42.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07791
import Theorems.hex_2d.hex_c3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07792
import Theorems.hex_0a.hex_73.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07793
import Theorems.hex_03.hex_02.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07794
import Theorems.hex_f5.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07795
import Theorems.hex_72.hex_39.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07796
import Theorems.hex_c7.hex_68.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07797
import Theorems.hex_0a.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07798
import Theorems.hex_fe.hex_b5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07799
import Theorems.hex_aa.hex_ec.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07800
import Theorems.hex_54.hex_2f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07801
import Theorems.hex_d1.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07802
import Theorems.hex_fc.hex_e3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07803
import Theorems.hex_42.hex_83.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07804
import Theorems.hex_2c.hex_03.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07805
import Theorems.hex_0f.hex_47.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07806
import Theorems.hex_6d.hex_ad.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07807
import Theorems.hex_54.hex_5b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07808
import Theorems.hex_63.hex_1e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07809
import Theorems.hex_3c.hex_a0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07810
import Theorems.hex_c7.hex_0d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07811
import Theorems.hex_0f.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07812
import Theorems.hex_23.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07813
import Theorems.hex_1c.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07814
import Theorems.hex_f3.hex_cd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07815
import Theorems.hex_ed.hex_43.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07816
import Theorems.hex_59.hex_1e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07817
import Theorems.hex_8e.hex_f9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07818
import Theorems.hex_e0.hex_92.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07819
import Theorems.hex_9c.hex_77.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07820
import Theorems.hex_70.hex_ab.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07821
import Theorems.hex_b1.hex_9f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07822
import Theorems.hex_c7.hex_d1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07823
import Theorems.hex_ca.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07824
import Theorems.hex_1f.hex_b3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07825
import Theorems.hex_42.hex_32.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07826
import Theorems.hex_07.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07827
import Theorems.hex_0d.hex_0d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07828
import Theorems.hex_fd.hex_98.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07829
import Theorems.hex_68.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07830
import Theorems.hex_e6.hex_aa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07831
import Theorems.hex_7e.hex_b7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07832
import Theorems.hex_a3.hex_99.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07833
import Theorems.hex_2d.hex_53.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07834
import Theorems.hex_7a.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07835

theorem solution (n : Nat)
    (hn : 8198927391296255473 < n) (hupper : n <= 9417226134267899261) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_8774574860431075067 : n ≤ 8774574860431075067 then
    if h_8481869152158087271 : n ≤ 8481869152158087271 then
      if h_8339198360907826031 : n ≤ 8339198360907826031 then
        if h_8268765329335556503 : n ≤ 8268765329335556503 then
          if h_8222140825583360899 : n ≤ 8222140825583360899 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07787 n (by omega) (by omega)
          else
            if h_8245420189445418157 : n ≤ 8245420189445418157 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07788 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07789 n (by omega) (by omega)
        else
          if h_8292176736457131799 : n ≤ 8292176736457131799 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07790 n (by omega) (by omega)
          else
            if h_8315654291688694619 : n ≤ 8315654291688694619 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07791 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07792 n (by omega) (by omega)
      else
        if h_8410231411764896059 : n ≤ 8410231411764896059 then
          if h_8362809114086696519 : n ≤ 8362809114086696519 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07793 n (by omega) (by omega)
          else
            if h_8386486767779204983 : n ≤ 8386486767779204983 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07794 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07795 n (by omega) (by omega)
        else
          if h_8434043363078865991 : n ≤ 8434043363078865991 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07796 n (by omega) (by omega)
          else
            if h_8457922444093513003 : n ≤ 8457922444093513003 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07797 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07798 n (by omega) (by omega)
    else
      if h_8626980190015020293 : n ≤ 8626980190015020293 then
        if h_8554116966875175889 : n ≤ 8554116966875175889 then
          if h_8505883858530145649 : n ≤ 8505883858530145649 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07799 n (by omega) (by omega)
          else
            if h_8529966468269729377 : n ≤ 8529966468269729377 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07800 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07801 n (by omega) (by omega)
        else
          if h_8578335832538073383 : n ≤ 8578335832538073383 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07802 n (by omega) (by omega)
          else
            if h_8602623597204935743 : n ≤ 8602623597204935743 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07803 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07804 n (by omega) (by omega)
      else
        if h_8700464596186241369 : n ≤ 8700464596186241369 then
          if h_8651405780770589087 : n ≤ 8651405780770589087 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07805 n (by omega) (by omega)
          else
            if h_8675900569296012089 : n ≤ 8675900569296012089 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07806 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07807 n (by omega) (by omega)
        else
          if h_8725098090710973949 : n ≤ 8725098090710973949 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07808 n (by omega) (by omega)
          else
            if h_8749801502223680411 : n ≤ 8749801502223680411 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07809 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07810 n (by omega) (by omega)
  else
    if h_9077381944440643313 : n ≤ 9077381944440643313 then
      if h_8924694313070028349 : n ≤ 8924694313070028349 then
        if h_8849316280445905721 : n ≤ 8849316280445905721 then
          if h_8799418088362987117 : n ≤ 8799418088362987117 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07811 n (by omega) (by omega)
          else
            if h_8824331934311928823 : n ≤ 8824331934311928823 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07812 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07813 n (by omega) (by omega)
        else
          if h_8874371401373672539 : n ≤ 8874371401373672539 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07814 n (by omega) (by omega)
          else
            if h_8899497310715226763 : n ≤ 8899497310715226763 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07815 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07816 n (by omega) (by omega)
      else
        if h_9000714349103767949 : n ≤ 9000714349103767949 then
          if h_8949962733380481469 : n ≤ 8949962733380481469 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07817 n (by omega) (by omega)
          else
            if h_8975302572465320867 : n ≤ 8975302572465320867 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07818 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07819 n (by omega) (by omega)
        else
          if h_9026198035113792083 : n ≤ 9026198035113792083 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07820 n (by omega) (by omega)
          else
            if h_9051753656294805649 : n ≤ 9051753656294805649 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07821 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07822 n (by omega) (by omega)
    else
      if h_9232681667700063179 : n ≤ 9232681667700063179 then
        if h_9154702316844721919 : n ≤ 9154702316844721919 then
          if h_9103082637282072001 : n ≤ 9103082637282072001 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07823 n (by omega) (by omega)
          else
            if h_9128856069248355529 : n ≤ 9128856069248355529 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07824 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07825 n (by omega) (by omega)
        else
          if h_9180622048837940273 : n ≤ 9180622048837940273 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07826 n (by omega) (by omega)
          else
            if h_9206615166332339827 : n ≤ 9206615166332339827 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07827 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07828 n (by omega) (by omega)
      else
        if h_9311325201252476767 : n ≤ 9311325201252476767 then
          if h_9258822140821453789 : n ≤ 9258822140821453789 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07829 n (by omega) (by omega)
          else
            if h_9285036711323785561 : n ≤ 9285036711323785561 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07830 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07831 n (by omega) (by omega)
        else
          if h_9364125833632411397 : n ≤ 9364125833632411397 then
            if h_9337688299926851149 : n ≤ 9337688299926851149 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07832 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07833 n (by omega) (by omega)
          else
            if h_9390638500306986007 : n ≤ 9390638500306986007 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07834 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07835 n (by omega) (by omega)
