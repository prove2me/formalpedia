-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_s18
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:13:48.041628+00:00
-- url     : https://prove2.me/submissions/cb67f902-b86e-4563-ba04-84680fc77b2b

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_43.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0851
import Theorems.hex_29.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0852
import Theorems.hex_ae.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0853
import Theorems.hex_5f.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0854
import Theorems.hex_c0.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0855
import Theorems.hex_b5.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0856
import Theorems.hex_7f.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0857
import Theorems.hex_1d.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0858
import Theorems.hex_50.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0859
import Theorems.hex_5a.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0860
import Theorems.hex_da.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0861
import Theorems.hex_d0.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0862
import Theorems.hex_e8.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0863
import Theorems.hex_fd.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0864
import Theorems.hex_76.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0865
import Theorems.hex_6d.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0866
import Theorems.hex_22.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0867
import Theorems.hex_87.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0868
import Theorems.hex_2f.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0869
import Theorems.hex_02.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0870
import Theorems.hex_09.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0871
import Theorems.hex_f2.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0872
import Theorems.hex_05.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0873
import Theorems.hex_1b.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0874
import Theorems.hex_42.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0875
import Theorems.hex_40.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0876
import Theorems.hex_25.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0877
import Theorems.hex_55.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0878
import Theorems.hex_ba.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0879
import Theorems.hex_a2.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0880
import Theorems.hex_3e.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0881
import Theorems.hex_80.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0882
import Theorems.hex_6e.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0883
import Theorems.hex_28.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0884
import Theorems.hex_12.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0885
import Theorems.hex_34.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0886
import Theorems.hex_cd.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0887
import Theorems.hex_2d.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0888
import Theorems.hex_b1.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0889
import Theorems.hex_53.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0890
import Theorems.hex_6a.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0891
import Theorems.hex_ad.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0892
import Theorems.hex_12.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0893
import Theorems.hex_5e.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0894
import Theorems.hex_27.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0895
import Theorems.hex_94.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0896
import Theorems.hex_4d.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0897
import Theorems.hex_44.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0898
import Theorems.hex_df.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0899
import Theorems.hex_cc.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0900

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50365000 <= b) (hhi : b < 50365500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50365250 : b < 50365250 then
    if h_50365120 : b < 50365120 then
      if h_50365060 : b < 50365060 then
        if h_50365030 : b < 50365030 then
          if h_50365010 : b < 50365010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0851 b hb (by omega) (by omega)
          else
            if h_50365020 : b < 50365020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0852 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0853 b hb (by omega) (by omega)
        else
          if h_50365040 : b < 50365040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0854 b hb (by omega) (by omega)
          else
            if h_50365050 : b < 50365050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0855 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0856 b hb (by omega) (by omega)
      else
        if h_50365090 : b < 50365090 then
          if h_50365070 : b < 50365070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0857 b hb (by omega) (by omega)
          else
            if h_50365080 : b < 50365080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0858 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0859 b hb (by omega) (by omega)
        else
          if h_50365100 : b < 50365100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0860 b hb (by omega) (by omega)
          else
            if h_50365110 : b < 50365110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0861 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0862 b hb (by omega) (by omega)
    else
      if h_50365180 : b < 50365180 then
        if h_50365150 : b < 50365150 then
          if h_50365130 : b < 50365130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0863 b hb (by omega) (by omega)
          else
            if h_50365140 : b < 50365140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0864 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0865 b hb (by omega) (by omega)
        else
          if h_50365160 : b < 50365160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0866 b hb (by omega) (by omega)
          else
            if h_50365170 : b < 50365170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0867 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0868 b hb (by omega) (by omega)
      else
        if h_50365210 : b < 50365210 then
          if h_50365190 : b < 50365190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0869 b hb (by omega) (by omega)
          else
            if h_50365200 : b < 50365200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0870 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0871 b hb (by omega) (by omega)
        else
          if h_50365230 : b < 50365230 then
            if h_50365220 : b < 50365220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0872 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0873 b hb (by omega) (by omega)
          else
            if h_50365240 : b < 50365240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0874 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0875 b hb (by omega) (by omega)
  else
    if h_50365370 : b < 50365370 then
      if h_50365310 : b < 50365310 then
        if h_50365280 : b < 50365280 then
          if h_50365260 : b < 50365260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0876 b hb (by omega) (by omega)
          else
            if h_50365270 : b < 50365270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0877 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0878 b hb (by omega) (by omega)
        else
          if h_50365290 : b < 50365290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0879 b hb (by omega) (by omega)
          else
            if h_50365300 : b < 50365300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0880 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0881 b hb (by omega) (by omega)
      else
        if h_50365340 : b < 50365340 then
          if h_50365320 : b < 50365320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0882 b hb (by omega) (by omega)
          else
            if h_50365330 : b < 50365330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0883 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0884 b hb (by omega) (by omega)
        else
          if h_50365350 : b < 50365350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0885 b hb (by omega) (by omega)
          else
            if h_50365360 : b < 50365360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0886 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0887 b hb (by omega) (by omega)
    else
      if h_50365430 : b < 50365430 then
        if h_50365400 : b < 50365400 then
          if h_50365380 : b < 50365380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0888 b hb (by omega) (by omega)
          else
            if h_50365390 : b < 50365390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0889 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0890 b hb (by omega) (by omega)
        else
          if h_50365410 : b < 50365410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0891 b hb (by omega) (by omega)
          else
            if h_50365420 : b < 50365420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0892 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0893 b hb (by omega) (by omega)
      else
        if h_50365460 : b < 50365460 then
          if h_50365440 : b < 50365440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0894 b hb (by omega) (by omega)
          else
            if h_50365450 : b < 50365450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0895 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0896 b hb (by omega) (by omega)
        else
          if h_50365480 : b < 50365480 then
            if h_50365470 : b < 50365470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0897 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0898 b hb (by omega) (by omega)
          else
            if h_50365490 : b < 50365490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0899 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0900 b hb (by omega) (by omega)
