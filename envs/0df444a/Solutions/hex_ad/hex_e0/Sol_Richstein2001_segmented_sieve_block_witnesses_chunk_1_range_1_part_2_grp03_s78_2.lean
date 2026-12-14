-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_s78
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T15:54:59.834464+00:00
-- url     : https://prove2.me/submissions/95b7d116-549c-412a-99da-fc5ec8e9540b

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_ec.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3851
import Theorems.hex_13.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3852
import Theorems.hex_d9.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3853
import Theorems.hex_43.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3854
import Theorems.hex_ab.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3855
import Theorems.hex_6b.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3856
import Theorems.hex_bc.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3857
import Theorems.hex_79.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3858
import Theorems.hex_eb.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3859
import Theorems.hex_2a.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3860
import Theorems.hex_b0.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3861
import Theorems.hex_a0.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3862
import Theorems.hex_b3.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3863
import Theorems.hex_fd.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3864
import Theorems.hex_eb.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3865
import Theorems.hex_2b.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3866
import Theorems.hex_c4.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3867
import Theorems.hex_34.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3868
import Theorems.hex_bd.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3869
import Theorems.hex_3c.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3870
import Theorems.hex_9d.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3871
import Theorems.hex_da.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3872
import Theorems.hex_a2.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3873
import Theorems.hex_c5.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3874
import Theorems.hex_84.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3875
import Theorems.hex_a8.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3876
import Theorems.hex_8b.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3877
import Theorems.hex_2d.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3878
import Theorems.hex_8b.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3879
import Theorems.hex_29.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3880
import Theorems.hex_3e.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3881
import Theorems.hex_43.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3882
import Theorems.hex_0a.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3883
import Theorems.hex_98.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3884
import Theorems.hex_1f.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3885
import Theorems.hex_5b.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3886
import Theorems.hex_47.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3887
import Theorems.hex_06.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3888
import Theorems.hex_f2.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3889
import Theorems.hex_91.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3890
import Theorems.hex_a6.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3891
import Theorems.hex_8c.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3892
import Theorems.hex_ed.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3893
import Theorems.hex_dd.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3894
import Theorems.hex_0e.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3895
import Theorems.hex_fe.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3896
import Theorems.hex_93.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3897
import Theorems.hex_7e.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3898
import Theorems.hex_e0.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3899
import Theorems.hex_b4.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3900

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51118500 <= b) (hhi : b < 51119000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51118750 : b < 51118750 then
    if h_51118620 : b < 51118620 then
      if h_51118560 : b < 51118560 then
        if h_51118530 : b < 51118530 then
          if h_51118510 : b < 51118510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3851 b hb (by omega) (by omega)
          else
            if h_51118520 : b < 51118520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3852 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3853 b hb (by omega) (by omega)
        else
          if h_51118540 : b < 51118540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3854 b hb (by omega) (by omega)
          else
            if h_51118550 : b < 51118550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3855 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3856 b hb (by omega) (by omega)
      else
        if h_51118590 : b < 51118590 then
          if h_51118570 : b < 51118570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3857 b hb (by omega) (by omega)
          else
            if h_51118580 : b < 51118580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3858 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3859 b hb (by omega) (by omega)
        else
          if h_51118600 : b < 51118600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3860 b hb (by omega) (by omega)
          else
            if h_51118610 : b < 51118610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3861 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3862 b hb (by omega) (by omega)
    else
      if h_51118680 : b < 51118680 then
        if h_51118650 : b < 51118650 then
          if h_51118630 : b < 51118630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3863 b hb (by omega) (by omega)
          else
            if h_51118640 : b < 51118640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3864 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3865 b hb (by omega) (by omega)
        else
          if h_51118660 : b < 51118660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3866 b hb (by omega) (by omega)
          else
            if h_51118670 : b < 51118670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3867 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3868 b hb (by omega) (by omega)
      else
        if h_51118710 : b < 51118710 then
          if h_51118690 : b < 51118690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3869 b hb (by omega) (by omega)
          else
            if h_51118700 : b < 51118700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3870 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3871 b hb (by omega) (by omega)
        else
          if h_51118730 : b < 51118730 then
            if h_51118720 : b < 51118720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3872 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3873 b hb (by omega) (by omega)
          else
            if h_51118740 : b < 51118740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3874 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3875 b hb (by omega) (by omega)
  else
    if h_51118870 : b < 51118870 then
      if h_51118810 : b < 51118810 then
        if h_51118780 : b < 51118780 then
          if h_51118760 : b < 51118760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3876 b hb (by omega) (by omega)
          else
            if h_51118770 : b < 51118770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3877 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3878 b hb (by omega) (by omega)
        else
          if h_51118790 : b < 51118790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3879 b hb (by omega) (by omega)
          else
            if h_51118800 : b < 51118800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3880 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3881 b hb (by omega) (by omega)
      else
        if h_51118840 : b < 51118840 then
          if h_51118820 : b < 51118820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3882 b hb (by omega) (by omega)
          else
            if h_51118830 : b < 51118830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3883 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3884 b hb (by omega) (by omega)
        else
          if h_51118850 : b < 51118850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3885 b hb (by omega) (by omega)
          else
            if h_51118860 : b < 51118860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3886 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3887 b hb (by omega) (by omega)
    else
      if h_51118930 : b < 51118930 then
        if h_51118900 : b < 51118900 then
          if h_51118880 : b < 51118880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3888 b hb (by omega) (by omega)
          else
            if h_51118890 : b < 51118890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3889 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3890 b hb (by omega) (by omega)
        else
          if h_51118910 : b < 51118910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3891 b hb (by omega) (by omega)
          else
            if h_51118920 : b < 51118920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3892 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3893 b hb (by omega) (by omega)
      else
        if h_51118960 : b < 51118960 then
          if h_51118940 : b < 51118940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3894 b hb (by omega) (by omega)
          else
            if h_51118950 : b < 51118950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3895 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3896 b hb (by omega) (by omega)
        else
          if h_51118980 : b < 51118980 then
            if h_51118970 : b < 51118970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3897 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3898 b hb (by omega) (by omega)
          else
            if h_51118990 : b < 51118990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3899 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3900 b hb (by omega) (by omega)
