-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp078
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:13:32.403114+00:00
-- url     : https://prove2.me/submissions/33718c66-c7ea-48b4-9270-ccc50a7f26db

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_e8.hex_b6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03851
import Theorems.hex_71.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03852
import Theorems.hex_31.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03853
import Theorems.hex_81.hex_cc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03854
import Theorems.hex_26.hex_81.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03855
import Theorems.hex_53.hex_77.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03856
import Theorems.hex_a7.hex_fc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03857
import Theorems.hex_cb.hex_7e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03858
import Theorems.hex_06.hex_1e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03859
import Theorems.hex_db.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03860
import Theorems.hex_c0.hex_ba.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03861
import Theorems.hex_43.hex_4e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03862
import Theorems.hex_6f.hex_64.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03863
import Theorems.hex_b2.hex_db.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03864
import Theorems.hex_c6.hex_f8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03865
import Theorems.hex_11.hex_6c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03866
import Theorems.hex_5b.hex_60.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03867
import Theorems.hex_9f.hex_03.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03868
import Theorems.hex_ec.hex_4a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03869
import Theorems.hex_9f.hex_a3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03870
import Theorems.hex_06.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03871
import Theorems.hex_a8.hex_d5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03872
import Theorems.hex_dd.hex_3a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03873
import Theorems.hex_a7.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03874
import Theorems.hex_52.hex_22.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03875
import Theorems.hex_12.hex_ba.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03876
import Theorems.hex_b6.hex_a9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03877
import Theorems.hex_f1.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03878
import Theorems.hex_79.hex_53.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03879
import Theorems.hex_e9.hex_06.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03880
import Theorems.hex_33.hex_5e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03881
import Theorems.hex_f0.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03882
import Theorems.hex_86.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03883
import Theorems.hex_ea.hex_0a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03884
import Theorems.hex_a0.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03885
import Theorems.hex_2f.hex_b6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03886
import Theorems.hex_a1.hex_8b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03887
import Theorems.hex_07.hex_f5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03888
import Theorems.hex_cb.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03889
import Theorems.hex_7b.hex_f1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03890
import Theorems.hex_9b.hex_d7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03891
import Theorems.hex_21.hex_fe.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03892
import Theorems.hex_d4.hex_9f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03893
import Theorems.hex_a9.hex_c5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03894
import Theorems.hex_73.hex_92.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03895
import Theorems.hex_a4.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03896
import Theorems.hex_1c.hex_16.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03897
import Theorems.hex_87.hex_cd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03898
import Theorems.hex_a8.hex_b0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03899
import Theorems.hex_1f.hex_64.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03900

theorem solution (n : Nat)
    (hn : 124030886084041 < n) (hupper : n <= 140346528528637) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_131936743525891 : n ≤ 131936743525891 then
    if h_127764760494247 : n ≤ 127764760494247 then
      if h_125883980134259 : n ≤ 125883980134259 then
        if h_124953997934629 : n ≤ 124953997934629 then
          if h_124337829802909 : n ≤ 124337829802909 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03851 n (by omega) (by omega)
          else
            if h_124645533126551 : n ≤ 124645533126551 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03852 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03853 n (by omega) (by omega)
        else
          if h_125263226111713 : n ≤ 125263226111713 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03854 n (by omega) (by omega)
          else
            if h_125573219546989 : n ≤ 125573219546989 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03855 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03856 n (by omega) (by omega)
      else
        if h_126820883816173 : n ≤ 126820883816173 then
          if h_126195509772047 : n ≤ 126195509772047 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03857 n (by omega) (by omega)
          else
            if h_126507810363227 : n ≤ 126507810363227 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03858 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03859 n (by omega) (by omega)
        else
          if h_127134732043133 : n ≤ 127134732043133 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03860 n (by omega) (by omega)
          else
            if h_127449356961821 : n ≤ 127449356961821 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03861 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03862 n (by omega) (by omega)
    else
      if h_129673640814269 : n ≤ 129673640814269 then
        if h_128715662065847 : n ≤ 128715662065847 then
          if h_128080944567073 : n ≤ 128080944567073 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03863 n (by omega) (by omega)
          else
            if h_128397911112169 : n ≤ 128397911112169 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03864 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03865 n (by omega) (by omega)
        else
          if h_129034199369249 : n ≤ 129034199369249 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03866 n (by omega) (by omega)
          else
            if h_129353524968407 : n ≤ 129353524968407 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03867 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03868 n (by omega) (by omega)
      else
        if h_130638749411993 : n ≤ 130638749411993 then
          if h_129994548862271 : n ≤ 129994548862271 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03869 n (by omega) (by omega)
          else
            if h_130316251073051 : n ≤ 130316251073051 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03870 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03871 n (by omega) (by omega)
        else
          if h_131286142359859 : n ≤ 131286142359859 then
            if h_130962045849241 : n ≤ 130962045849241 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03872 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03873 n (by omega) (by omega)
          else
            if h_131611040923757 : n ≤ 131611040923757 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03874 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03875 n (by omega) (by omega)
  else
    if h_135908618967881 : n ≤ 135908618967881 then
      if h_133907955714859 : n ≤ 133907955714859 then
        if h_132918695484229 : n ≤ 132918695484229 then
          if h_132263252156039 : n ≤ 132263252156039 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03876 n (by omega) (by omega)
          else
            if h_132590568808967 : n ≤ 132590568808967 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03877 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03878 n (by omega) (by omega)
        else
          if h_133247634186461 : n ≤ 133247634186461 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03879 n (by omega) (by omega)
          else
            if h_133577386925119 : n ≤ 133577386925119 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03880 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03881 n (by omega) (by omega)
      else
        if h_134904578610377 : n ≤ 134904578610377 then
          if h_134239342575139 : n ≤ 134239342575139 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03882 n (by omega) (by omega)
          else
            if h_134571549530497 : n ≤ 134571549530497 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03883 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03884 n (by omega) (by omega)
        else
          if h_135238431849233 : n ≤ 135238431849233 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03885 n (by omega) (by omega)
          else
            if h_135573111286849 : n ≤ 135573111286849 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03886 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03887 n (by omega) (by omega)
    else
      if h_137939173300969 : n ≤ 137939173300969 then
        if h_136920131992877 : n ≤ 136920131992877 then
          if h_136244956941887 : n ≤ 136244956941887 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03888 n (by omega) (by omega)
          else
            if h_136582127263613 : n ≤ 136582127263613 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03889 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03890 n (by omega) (by omega)
        else
          if h_137258973194729 : n ≤ 137258973194729 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03891 n (by omega) (by omega)
          else
            if h_137598652939091 : n ≤ 137598652939091 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03892 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03893 n (by omega) (by omega)
      else
        if h_138965798922593 : n ≤ 138965798922593 then
          if h_138280536361103 : n ≤ 138280536361103 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03894 n (by omega) (by omega)
          else
            if h_138622744204801 : n ≤ 138622744204801 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03895 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03896 n (by omega) (by omega)
        else
          if h_139654457368703 : n ≤ 139654457368703 then
            if h_139309702610167 : n ≤ 139309702610167 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03897 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03898 n (by omega) (by omega)
          else
            if h_140000065304461 : n ≤ 140000065304461 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03899 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03900 n (by omega) (by omega)
