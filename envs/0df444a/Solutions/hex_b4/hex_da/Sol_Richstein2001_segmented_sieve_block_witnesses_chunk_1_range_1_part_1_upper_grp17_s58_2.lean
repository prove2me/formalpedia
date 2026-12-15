-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_s58
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:45:20.464265+00:00
-- url     : https://prove2.me/submissions/987c754d-54cd-445f-bc61-df2039469f7e

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_11.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2851
import Theorems.hex_7a.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2852
import Theorems.hex_96.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2853
import Theorems.hex_9c.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2854
import Theorems.hex_d1.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2855
import Theorems.hex_f0.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2856
import Theorems.hex_c2.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2857
import Theorems.hex_35.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2858
import Theorems.hex_f6.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2859
import Theorems.hex_00.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2860
import Theorems.hex_51.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2861
import Theorems.hex_a3.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2862
import Theorems.hex_ba.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2863
import Theorems.hex_83.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2864
import Theorems.hex_5a.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2865
import Theorems.hex_61.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2866
import Theorems.hex_0e.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2867
import Theorems.hex_8d.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2868
import Theorems.hex_fa.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2869
import Theorems.hex_42.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2870
import Theorems.hex_c0.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2871
import Theorems.hex_71.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2872
import Theorems.hex_27.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2873
import Theorems.hex_cb.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2874
import Theorems.hex_73.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2875
import Theorems.hex_9d.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2876
import Theorems.hex_db.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2877
import Theorems.hex_9d.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2878
import Theorems.hex_ca.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2879
import Theorems.hex_42.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2880
import Theorems.hex_15.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2881
import Theorems.hex_8b.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2882
import Theorems.hex_a6.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2883
import Theorems.hex_62.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2884
import Theorems.hex_59.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2885
import Theorems.hex_94.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2886
import Theorems.hex_1c.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2887
import Theorems.hex_d3.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2888
import Theorems.hex_73.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2889
import Theorems.hex_7f.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2890
import Theorems.hex_80.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2891
import Theorems.hex_4d.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2892
import Theorems.hex_e1.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2893
import Theorems.hex_a0.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2894
import Theorems.hex_d5.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2895
import Theorems.hex_a0.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2896
import Theorems.hex_1a.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2897
import Theorems.hex_de.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2898
import Theorems.hex_5f.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2899
import Theorems.hex_25.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2900

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50830500 <= b) (hhi : b < 50831000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50830750 : b < 50830750 then
    if h_50830620 : b < 50830620 then
      if h_50830560 : b < 50830560 then
        if h_50830530 : b < 50830530 then
          if h_50830510 : b < 50830510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2851 b hb (by omega) (by omega)
          else
            if h_50830520 : b < 50830520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2852 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2853 b hb (by omega) (by omega)
        else
          if h_50830540 : b < 50830540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2854 b hb (by omega) (by omega)
          else
            if h_50830550 : b < 50830550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2855 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2856 b hb (by omega) (by omega)
      else
        if h_50830590 : b < 50830590 then
          if h_50830570 : b < 50830570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2857 b hb (by omega) (by omega)
          else
            if h_50830580 : b < 50830580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2858 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2859 b hb (by omega) (by omega)
        else
          if h_50830600 : b < 50830600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2860 b hb (by omega) (by omega)
          else
            if h_50830610 : b < 50830610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2861 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2862 b hb (by omega) (by omega)
    else
      if h_50830680 : b < 50830680 then
        if h_50830650 : b < 50830650 then
          if h_50830630 : b < 50830630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2863 b hb (by omega) (by omega)
          else
            if h_50830640 : b < 50830640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2864 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2865 b hb (by omega) (by omega)
        else
          if h_50830660 : b < 50830660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2866 b hb (by omega) (by omega)
          else
            if h_50830670 : b < 50830670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2867 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2868 b hb (by omega) (by omega)
      else
        if h_50830710 : b < 50830710 then
          if h_50830690 : b < 50830690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2869 b hb (by omega) (by omega)
          else
            if h_50830700 : b < 50830700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2870 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2871 b hb (by omega) (by omega)
        else
          if h_50830730 : b < 50830730 then
            if h_50830720 : b < 50830720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2872 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2873 b hb (by omega) (by omega)
          else
            if h_50830740 : b < 50830740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2874 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2875 b hb (by omega) (by omega)
  else
    if h_50830870 : b < 50830870 then
      if h_50830810 : b < 50830810 then
        if h_50830780 : b < 50830780 then
          if h_50830760 : b < 50830760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2876 b hb (by omega) (by omega)
          else
            if h_50830770 : b < 50830770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2877 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2878 b hb (by omega) (by omega)
        else
          if h_50830790 : b < 50830790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2879 b hb (by omega) (by omega)
          else
            if h_50830800 : b < 50830800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2880 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2881 b hb (by omega) (by omega)
      else
        if h_50830840 : b < 50830840 then
          if h_50830820 : b < 50830820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2882 b hb (by omega) (by omega)
          else
            if h_50830830 : b < 50830830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2883 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2884 b hb (by omega) (by omega)
        else
          if h_50830850 : b < 50830850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2885 b hb (by omega) (by omega)
          else
            if h_50830860 : b < 50830860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2886 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2887 b hb (by omega) (by omega)
    else
      if h_50830930 : b < 50830930 then
        if h_50830900 : b < 50830900 then
          if h_50830880 : b < 50830880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2888 b hb (by omega) (by omega)
          else
            if h_50830890 : b < 50830890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2889 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2890 b hb (by omega) (by omega)
        else
          if h_50830910 : b < 50830910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2891 b hb (by omega) (by omega)
          else
            if h_50830920 : b < 50830920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2892 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2893 b hb (by omega) (by omega)
      else
        if h_50830960 : b < 50830960 then
          if h_50830940 : b < 50830940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2894 b hb (by omega) (by omega)
          else
            if h_50830950 : b < 50830950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2895 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2896 b hb (by omega) (by omega)
        else
          if h_50830980 : b < 50830980 then
            if h_50830970 : b < 50830970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2897 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2898 b hb (by omega) (by omega)
          else
            if h_50830990 : b < 50830990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2899 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2900 b hb (by omega) (by omega)
