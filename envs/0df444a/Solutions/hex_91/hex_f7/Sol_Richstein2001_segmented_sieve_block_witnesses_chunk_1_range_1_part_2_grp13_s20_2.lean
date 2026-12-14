-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_s20
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:27:10.812287+00:00
-- url     : https://prove2.me/submissions/8846693a-caf9-479e-af95-3503cb46cb61

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_42.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0951
import Theorems.hex_3b.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0952
import Theorems.hex_0f.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0953
import Theorems.hex_22.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0954
import Theorems.hex_03.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0955
import Theorems.hex_d9.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0956
import Theorems.hex_97.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0957
import Theorems.hex_ce.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0958
import Theorems.hex_4e.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0959
import Theorems.hex_40.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0960
import Theorems.hex_b4.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0961
import Theorems.hex_c7.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0962
import Theorems.hex_0e.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0963
import Theorems.hex_46.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0964
import Theorems.hex_63.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0965
import Theorems.hex_fc.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0966
import Theorems.hex_bb.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0967
import Theorems.hex_d7.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0968
import Theorems.hex_ac.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0969
import Theorems.hex_de.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0970
import Theorems.hex_94.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0971
import Theorems.hex_c7.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0972
import Theorems.hex_18.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0973
import Theorems.hex_32.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0974
import Theorems.hex_42.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0975
import Theorems.hex_12.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0976
import Theorems.hex_60.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0977
import Theorems.hex_42.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0978
import Theorems.hex_af.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0979
import Theorems.hex_a7.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0980
import Theorems.hex_7a.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0981
import Theorems.hex_57.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0982
import Theorems.hex_10.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0983
import Theorems.hex_d3.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0984
import Theorems.hex_8d.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0985
import Theorems.hex_ca.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0986
import Theorems.hex_5b.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0987
import Theorems.hex_5d.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0988
import Theorems.hex_a2.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0989
import Theorems.hex_70.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0990
import Theorems.hex_ab.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0991
import Theorems.hex_62.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0992
import Theorems.hex_7c.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0993
import Theorems.hex_95.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0994
import Theorems.hex_fb.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0995
import Theorems.hex_b7.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0996
import Theorems.hex_54.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0997
import Theorems.hex_07.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0998
import Theorems.hex_a6.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0999
import Theorems.hex_d0.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1000

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51489500 <= b) (hhi : b < 51490000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51489750 : b < 51489750 then
    if h_51489620 : b < 51489620 then
      if h_51489560 : b < 51489560 then
        if h_51489530 : b < 51489530 then
          if h_51489510 : b < 51489510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0951 b hb (by omega) (by omega)
          else
            if h_51489520 : b < 51489520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0952 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0953 b hb (by omega) (by omega)
        else
          if h_51489540 : b < 51489540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0954 b hb (by omega) (by omega)
          else
            if h_51489550 : b < 51489550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0955 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0956 b hb (by omega) (by omega)
      else
        if h_51489590 : b < 51489590 then
          if h_51489570 : b < 51489570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0957 b hb (by omega) (by omega)
          else
            if h_51489580 : b < 51489580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0958 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0959 b hb (by omega) (by omega)
        else
          if h_51489600 : b < 51489600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0960 b hb (by omega) (by omega)
          else
            if h_51489610 : b < 51489610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0961 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0962 b hb (by omega) (by omega)
    else
      if h_51489680 : b < 51489680 then
        if h_51489650 : b < 51489650 then
          if h_51489630 : b < 51489630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0963 b hb (by omega) (by omega)
          else
            if h_51489640 : b < 51489640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0964 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0965 b hb (by omega) (by omega)
        else
          if h_51489660 : b < 51489660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0966 b hb (by omega) (by omega)
          else
            if h_51489670 : b < 51489670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0967 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0968 b hb (by omega) (by omega)
      else
        if h_51489710 : b < 51489710 then
          if h_51489690 : b < 51489690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0969 b hb (by omega) (by omega)
          else
            if h_51489700 : b < 51489700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0970 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0971 b hb (by omega) (by omega)
        else
          if h_51489730 : b < 51489730 then
            if h_51489720 : b < 51489720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0972 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0973 b hb (by omega) (by omega)
          else
            if h_51489740 : b < 51489740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0974 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0975 b hb (by omega) (by omega)
  else
    if h_51489870 : b < 51489870 then
      if h_51489810 : b < 51489810 then
        if h_51489780 : b < 51489780 then
          if h_51489760 : b < 51489760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0976 b hb (by omega) (by omega)
          else
            if h_51489770 : b < 51489770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0977 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0978 b hb (by omega) (by omega)
        else
          if h_51489790 : b < 51489790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0979 b hb (by omega) (by omega)
          else
            if h_51489800 : b < 51489800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0980 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0981 b hb (by omega) (by omega)
      else
        if h_51489840 : b < 51489840 then
          if h_51489820 : b < 51489820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0982 b hb (by omega) (by omega)
          else
            if h_51489830 : b < 51489830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0983 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0984 b hb (by omega) (by omega)
        else
          if h_51489850 : b < 51489850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0985 b hb (by omega) (by omega)
          else
            if h_51489860 : b < 51489860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0986 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0987 b hb (by omega) (by omega)
    else
      if h_51489930 : b < 51489930 then
        if h_51489900 : b < 51489900 then
          if h_51489880 : b < 51489880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0988 b hb (by omega) (by omega)
          else
            if h_51489890 : b < 51489890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0989 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0990 b hb (by omega) (by omega)
        else
          if h_51489910 : b < 51489910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0991 b hb (by omega) (by omega)
          else
            if h_51489920 : b < 51489920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0992 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0993 b hb (by omega) (by omega)
      else
        if h_51489960 : b < 51489960 then
          if h_51489940 : b < 51489940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0994 b hb (by omega) (by omega)
          else
            if h_51489950 : b < 51489950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0995 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0996 b hb (by omega) (by omega)
        else
          if h_51489980 : b < 51489980 then
            if h_51489970 : b < 51489970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0997 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0998 b hb (by omega) (by omega)
          else
            if h_51489990 : b < 51489990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0999 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k1000 b hb (by omega) (by omega)
