-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_s18
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:05:34.822219+00:00
-- url     : https://prove2.me/submissions/de9d3905-1eb3-4aed-8d04-1cb45b7fce2e

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_b0.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0851
import Theorems.hex_f1.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0852
import Theorems.hex_d3.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0853
import Theorems.hex_d9.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0854
import Theorems.hex_f2.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0855
import Theorems.hex_9a.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0856
import Theorems.hex_30.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0857
import Theorems.hex_2f.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0858
import Theorems.hex_72.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0859
import Theorems.hex_c1.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0860
import Theorems.hex_e6.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0861
import Theorems.hex_38.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0862
import Theorems.hex_e7.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0863
import Theorems.hex_b8.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0864
import Theorems.hex_d7.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0865
import Theorems.hex_ee.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0866
import Theorems.hex_b6.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0867
import Theorems.hex_00.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0868
import Theorems.hex_63.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0869
import Theorems.hex_24.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0870
import Theorems.hex_0b.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0871
import Theorems.hex_e6.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0872
import Theorems.hex_7d.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0873
import Theorems.hex_5a.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0874
import Theorems.hex_de.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0875
import Theorems.hex_1c.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0876
import Theorems.hex_d3.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0877
import Theorems.hex_01.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0878
import Theorems.hex_b6.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0879
import Theorems.hex_ec.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0880
import Theorems.hex_02.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0881
import Theorems.hex_48.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0882
import Theorems.hex_a5.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0883
import Theorems.hex_21.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0884
import Theorems.hex_9d.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0885
import Theorems.hex_f5.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0886
import Theorems.hex_93.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0887
import Theorems.hex_e4.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0888
import Theorems.hex_83.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0889
import Theorems.hex_77.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0890
import Theorems.hex_73.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0891
import Theorems.hex_07.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0892
import Theorems.hex_d9.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0893
import Theorems.hex_56.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0894
import Theorems.hex_42.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0895
import Theorems.hex_a8.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0896
import Theorems.hex_b8.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0897
import Theorems.hex_fe.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0898
import Theorems.hex_13.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0899
import Theorems.hex_67.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0900

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51808500 <= b) (hhi : b < 51809000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51808750 : b < 51808750 then
    if h_51808620 : b < 51808620 then
      if h_51808560 : b < 51808560 then
        if h_51808530 : b < 51808530 then
          if h_51808510 : b < 51808510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0851 b hb (by omega) (by omega)
          else
            if h_51808520 : b < 51808520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0852 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0853 b hb (by omega) (by omega)
        else
          if h_51808540 : b < 51808540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0854 b hb (by omega) (by omega)
          else
            if h_51808550 : b < 51808550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0855 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0856 b hb (by omega) (by omega)
      else
        if h_51808590 : b < 51808590 then
          if h_51808570 : b < 51808570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0857 b hb (by omega) (by omega)
          else
            if h_51808580 : b < 51808580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0858 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0859 b hb (by omega) (by omega)
        else
          if h_51808600 : b < 51808600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0860 b hb (by omega) (by omega)
          else
            if h_51808610 : b < 51808610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0861 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0862 b hb (by omega) (by omega)
    else
      if h_51808680 : b < 51808680 then
        if h_51808650 : b < 51808650 then
          if h_51808630 : b < 51808630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0863 b hb (by omega) (by omega)
          else
            if h_51808640 : b < 51808640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0864 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0865 b hb (by omega) (by omega)
        else
          if h_51808660 : b < 51808660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0866 b hb (by omega) (by omega)
          else
            if h_51808670 : b < 51808670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0867 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0868 b hb (by omega) (by omega)
      else
        if h_51808710 : b < 51808710 then
          if h_51808690 : b < 51808690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0869 b hb (by omega) (by omega)
          else
            if h_51808700 : b < 51808700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0870 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0871 b hb (by omega) (by omega)
        else
          if h_51808730 : b < 51808730 then
            if h_51808720 : b < 51808720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0872 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0873 b hb (by omega) (by omega)
          else
            if h_51808740 : b < 51808740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0874 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0875 b hb (by omega) (by omega)
  else
    if h_51808870 : b < 51808870 then
      if h_51808810 : b < 51808810 then
        if h_51808780 : b < 51808780 then
          if h_51808760 : b < 51808760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0876 b hb (by omega) (by omega)
          else
            if h_51808770 : b < 51808770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0877 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0878 b hb (by omega) (by omega)
        else
          if h_51808790 : b < 51808790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0879 b hb (by omega) (by omega)
          else
            if h_51808800 : b < 51808800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0880 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0881 b hb (by omega) (by omega)
      else
        if h_51808840 : b < 51808840 then
          if h_51808820 : b < 51808820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0882 b hb (by omega) (by omega)
          else
            if h_51808830 : b < 51808830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0883 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0884 b hb (by omega) (by omega)
        else
          if h_51808850 : b < 51808850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0885 b hb (by omega) (by omega)
          else
            if h_51808860 : b < 51808860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0886 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0887 b hb (by omega) (by omega)
    else
      if h_51808930 : b < 51808930 then
        if h_51808900 : b < 51808900 then
          if h_51808880 : b < 51808880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0888 b hb (by omega) (by omega)
          else
            if h_51808890 : b < 51808890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0889 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0890 b hb (by omega) (by omega)
        else
          if h_51808910 : b < 51808910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0891 b hb (by omega) (by omega)
          else
            if h_51808920 : b < 51808920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0892 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0893 b hb (by omega) (by omega)
      else
        if h_51808960 : b < 51808960 then
          if h_51808940 : b < 51808940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0894 b hb (by omega) (by omega)
          else
            if h_51808950 : b < 51808950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0895 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0896 b hb (by omega) (by omega)
        else
          if h_51808980 : b < 51808980 then
            if h_51808970 : b < 51808970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0897 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0898 b hb (by omega) (by omega)
          else
            if h_51808990 : b < 51808990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0899 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k0900 b hb (by omega) (by omega)
