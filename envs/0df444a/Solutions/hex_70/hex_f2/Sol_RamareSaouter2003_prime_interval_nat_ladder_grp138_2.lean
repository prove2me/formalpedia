-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp138
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:20.166145+00:00
-- url     : https://prove2.me/submissions/943f45d6-6e0f-4b44-9221-751ee44a7316

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_bf.hex_dc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06851
import Theorems.hex_85.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06852
import Theorems.hex_4a.hex_38.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06853
import Theorems.hex_25.hex_1e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06854
import Theorems.hex_52.hex_15.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06855
import Theorems.hex_98.hex_5d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06856
import Theorems.hex_64.hex_e1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06857
import Theorems.hex_93.hex_8c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06858
import Theorems.hex_5c.hex_dc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06859
import Theorems.hex_50.hex_63.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06860
import Theorems.hex_4b.hex_af.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06861
import Theorems.hex_a3.hex_38.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06862
import Theorems.hex_93.hex_5b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06863
import Theorems.hex_bd.hex_de.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06864
import Theorems.hex_38.hex_3d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06865
import Theorems.hex_4f.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06866
import Theorems.hex_3e.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06867
import Theorems.hex_de.hex_a0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06868
import Theorems.hex_f4.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06869
import Theorems.hex_c3.hex_95.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06870
import Theorems.hex_11.hex_85.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06871
import Theorems.hex_0e.hex_f0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06872
import Theorems.hex_d0.hex_9e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06873
import Theorems.hex_63.hex_02.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06874
import Theorems.hex_79.hex_9d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06875
import Theorems.hex_c1.hex_df.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06876
import Theorems.hex_e5.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06877
import Theorems.hex_21.hex_69.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06878
import Theorems.hex_30.hex_4c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06879
import Theorems.hex_a4.hex_c8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06880
import Theorems.hex_e9.hex_aa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06881
import Theorems.hex_b2.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06882
import Theorems.hex_b0.hex_76.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06883
import Theorems.hex_45.hex_7c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06884
import Theorems.hex_48.hex_7d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06885
import Theorems.hex_e6.hex_a8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06886
import Theorems.hex_6b.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06887
import Theorems.hex_ff.hex_20.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06888
import Theorems.hex_c1.hex_bf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06889
import Theorems.hex_0b.hex_a1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06890
import Theorems.hex_1f.hex_45.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06891
import Theorems.hex_55.hex_d2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06892
import Theorems.hex_64.hex_fe.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06893
import Theorems.hex_70.hex_56.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06894
import Theorems.hex_e4.hex_f9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06895
import Theorems.hex_5d.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06896
import Theorems.hex_ff.hex_d1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06897
import Theorems.hex_19.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06898
import Theorems.hex_c4.hex_05.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06899
import Theorems.hex_0e.hex_74.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06900

theorem solution (n : Nat)
    (hn : 581391753836179799 < n) (hupper : n <= 669672189073886627) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_623972542918763231 : n ≤ 623972542918763231 then
    if h_601455061496755519 : n ≤ 601455061496755519 then
      if h_591338284622405297 : n ≤ 591338284622405297 then
        if h_586343962612248559 : n ≤ 586343962612248559 then
          if h_583037847007938689 : n ≤ 583037847007938689 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06851 n (by omega) (by omega)
          else
            if h_584688585644848957 : n ≤ 584688585644848957 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06852 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06853 n (by omega) (by omega)
        else
          if h_588004075130276683 : n ≤ 588004075130276683 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06854 n (by omega) (by omega)
          else
            if h_589668872009602519 : n ≤ 589668872009602519 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06855 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06856 n (by omega) (by omega)
      else
        if h_596375187213610799 : n ≤ 596375187213610799 then
          if h_593012522847003869 : n ≤ 593012522847003869 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06857 n (by omega) (by omega)
          else
            if h_594691499893576529 : n ≤ 594691499893576529 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06858 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06859 n (by omega) (by omega)
        else
          if h_598063676744247589 : n ≤ 598063676744247589 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06860 n (by omega) (by omega)
          else
            if h_599756969378068919 : n ≤ 599756969378068919 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06861 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06862 n (by omega) (by omega)
    else
      if h_611744908013686679 : n ≤ 611744908013686679 then
        if h_606578237790704149 : n ≤ 606578237790704149 then
          if h_603157960074432979 : n ≤ 603157960074432979 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06863 n (by omega) (by omega)
          else
            if h_604865681599229933 : n ≤ 604865681599229933 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06864 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06865 n (by omega) (by omega)
        else
          if h_608295625012463867 : n ≤ 608295625012463867 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06866 n (by omega) (by omega)
          else
            if h_610017884524468489 : n ≤ 610017884524468489 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06867 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06868 n (by omega) (by omega)
      else
        if h_616955692579240249 : n ≤ 616955692579240249 then
          if h_613476910490612953 : n ≤ 613476910490612953 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06869 n (by omega) (by omega)
          else
            if h_615213838261824203 : n ≤ 615213838261824203 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06870 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06871 n (by omega) (by omega)
        else
          if h_620454194056378433 : n ≤ 620454194056378433 then
            if h_618702474300448061 : n ≤ 618702474300448061 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06872 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06873 n (by omega) (by omega)
          else
            if h_622210881115916507 : n ≤ 622210881115916507 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06874 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06875 n (by omega) (by omega)
  else
    if h_645505474295806057 : n ≤ 645505474295806057 then
      if h_634647678988563829 : n ≤ 634647678988563829 then
        if h_629287477613037587 : n ≤ 629287477613037587 then
          if h_625739166269349409 : n ≤ 625739166269349409 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06876 n (by omega) (by omega)
          else
            if h_627510815544863603 : n ≤ 627510815544863603 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06877 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06878 n (by omega) (by omega)
        else
          if h_631069177457893219 : n ≤ 631069177457893219 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06879 n (by omega) (by omega)
          else
            if h_632855882756413891 : n ≤ 632855882756413891 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06880 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06881 n (by omega) (by omega)
      else
        if h_640053555581840921 : n ≤ 640053555581840921 then
          if h_636444548273773247 : n ≤ 636444548273773247 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06882 n (by omega) (by omega)
          else
            if h_638246506279632461 : n ≤ 638246506279632461 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06883 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06884 n (by omega) (by omega)
        else
          if h_641865705616286147 : n ≤ 641865705616286147 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06885 n (by omega) (by omega)
          else
            if h_643683013566513961 : n ≤ 643683013566513961 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06886 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06887 n (by omega) (by omega)
    else
      if h_656549084568346751 : n ≤ 656549084568346751 then
        if h_651003849589175833 : n ≤ 651003849589175833 then
          if h_647333090849039821 : n ≤ 647333090849039821 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06888 n (by omega) (by omega)
          else
            if h_649165888663183729 : n ≤ 649165888663183729 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06889 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06890 n (by omega) (by omega)
        else
          if h_652847031372457591 : n ≤ 652847031372457591 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06891 n (by omega) (by omega)
          else
            if h_654695440469464099 : n ≤ 654695440469464099 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06892 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06893 n (by omega) (by omega)
      else
        if h_662141445766269263 : n ≤ 662141445766269263 then
          if h_658407932604854879 : n ≤ 658407932604854879 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06894 n (by omega) (by omega)
          else
            if h_660272016835653491 : n ≤ 660272016835653491 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06895 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06896 n (by omega) (by omega)
        else
          if h_665896187835789353 : n ≤ 665896187835789353 then
            if h_664016167311047893 : n ≤ 664016167311047893 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06897 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06898 n (by omega) (by omega)
          else
            if h_667781533458906677 : n ≤ 667781533458906677 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06899 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06900 n (by omega) (by omega)
