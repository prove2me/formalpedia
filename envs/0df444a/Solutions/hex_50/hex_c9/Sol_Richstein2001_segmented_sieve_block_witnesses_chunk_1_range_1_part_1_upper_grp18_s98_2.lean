-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_s98
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:50:05.326644+00:00
-- url     : https://prove2.me/submissions/50f32e74-5db9-4289-8693-f1626c123aa8

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_ec.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4851
import Theorems.hex_84.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4852
import Theorems.hex_e8.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4853
import Theorems.hex_47.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4854
import Theorems.hex_42.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4855
import Theorems.hex_9f.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4856
import Theorems.hex_13.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4857
import Theorems.hex_9a.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4858
import Theorems.hex_b2.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4859
import Theorems.hex_d6.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4860
import Theorems.hex_70.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4861
import Theorems.hex_cd.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4862
import Theorems.hex_f3.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4863
import Theorems.hex_fa.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4864
import Theorems.hex_c4.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4865
import Theorems.hex_83.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4866
import Theorems.hex_d4.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4867
import Theorems.hex_21.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4868
import Theorems.hex_93.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4869
import Theorems.hex_3e.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4870
import Theorems.hex_38.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4871
import Theorems.hex_a9.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4872
import Theorems.hex_c8.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4873
import Theorems.hex_c1.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4874
import Theorems.hex_10.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4875
import Theorems.hex_2e.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4876
import Theorems.hex_df.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4877
import Theorems.hex_2c.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4878
import Theorems.hex_90.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4879
import Theorems.hex_96.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4880
import Theorems.hex_21.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4881
import Theorems.hex_eb.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4882
import Theorems.hex_f1.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4883
import Theorems.hex_1b.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4884
import Theorems.hex_d3.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4885
import Theorems.hex_ff.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4886
import Theorems.hex_5e.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4887
import Theorems.hex_5c.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4888
import Theorems.hex_ee.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4889
import Theorems.hex_3c.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4890
import Theorems.hex_d5.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4891
import Theorems.hex_52.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4892
import Theorems.hex_60.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4893
import Theorems.hex_22.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4894
import Theorems.hex_96.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4895
import Theorems.hex_21.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4896
import Theorems.hex_b9.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4897
import Theorems.hex_28.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4898
import Theorems.hex_e9.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4899
import Theorems.hex_0a.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4900

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50900000 <= b) (hhi : b < 50900500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50900250 : b < 50900250 then
    if h_50900120 : b < 50900120 then
      if h_50900060 : b < 50900060 then
        if h_50900030 : b < 50900030 then
          if h_50900010 : b < 50900010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4851 b hb (by omega) (by omega)
          else
            if h_50900020 : b < 50900020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4852 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4853 b hb (by omega) (by omega)
        else
          if h_50900040 : b < 50900040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4854 b hb (by omega) (by omega)
          else
            if h_50900050 : b < 50900050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4855 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4856 b hb (by omega) (by omega)
      else
        if h_50900090 : b < 50900090 then
          if h_50900070 : b < 50900070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4857 b hb (by omega) (by omega)
          else
            if h_50900080 : b < 50900080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4858 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4859 b hb (by omega) (by omega)
        else
          if h_50900100 : b < 50900100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4860 b hb (by omega) (by omega)
          else
            if h_50900110 : b < 50900110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4861 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4862 b hb (by omega) (by omega)
    else
      if h_50900180 : b < 50900180 then
        if h_50900150 : b < 50900150 then
          if h_50900130 : b < 50900130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4863 b hb (by omega) (by omega)
          else
            if h_50900140 : b < 50900140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4864 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4865 b hb (by omega) (by omega)
        else
          if h_50900160 : b < 50900160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4866 b hb (by omega) (by omega)
          else
            if h_50900170 : b < 50900170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4867 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4868 b hb (by omega) (by omega)
      else
        if h_50900210 : b < 50900210 then
          if h_50900190 : b < 50900190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4869 b hb (by omega) (by omega)
          else
            if h_50900200 : b < 50900200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4870 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4871 b hb (by omega) (by omega)
        else
          if h_50900230 : b < 50900230 then
            if h_50900220 : b < 50900220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4872 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4873 b hb (by omega) (by omega)
          else
            if h_50900240 : b < 50900240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4874 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4875 b hb (by omega) (by omega)
  else
    if h_50900370 : b < 50900370 then
      if h_50900310 : b < 50900310 then
        if h_50900280 : b < 50900280 then
          if h_50900260 : b < 50900260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4876 b hb (by omega) (by omega)
          else
            if h_50900270 : b < 50900270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4877 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4878 b hb (by omega) (by omega)
        else
          if h_50900290 : b < 50900290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4879 b hb (by omega) (by omega)
          else
            if h_50900300 : b < 50900300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4880 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4881 b hb (by omega) (by omega)
      else
        if h_50900340 : b < 50900340 then
          if h_50900320 : b < 50900320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4882 b hb (by omega) (by omega)
          else
            if h_50900330 : b < 50900330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4883 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4884 b hb (by omega) (by omega)
        else
          if h_50900350 : b < 50900350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4885 b hb (by omega) (by omega)
          else
            if h_50900360 : b < 50900360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4886 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4887 b hb (by omega) (by omega)
    else
      if h_50900430 : b < 50900430 then
        if h_50900400 : b < 50900400 then
          if h_50900380 : b < 50900380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4888 b hb (by omega) (by omega)
          else
            if h_50900390 : b < 50900390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4889 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4890 b hb (by omega) (by omega)
        else
          if h_50900410 : b < 50900410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4891 b hb (by omega) (by omega)
          else
            if h_50900420 : b < 50900420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4892 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4893 b hb (by omega) (by omega)
      else
        if h_50900460 : b < 50900460 then
          if h_50900440 : b < 50900440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4894 b hb (by omega) (by omega)
          else
            if h_50900450 : b < 50900450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4895 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4896 b hb (by omega) (by omega)
        else
          if h_50900480 : b < 50900480 then
            if h_50900470 : b < 50900470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4897 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4898 b hb (by omega) (by omega)
          else
            if h_50900490 : b < 50900490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4899 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k4900 b hb (by omega) (by omega)
