-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_s02
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:28:31.79914+00:00
-- url     : https://prove2.me/submissions/e438c367-587e-404c-a015-878f5901d1f4

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_a9.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0051
import Theorems.hex_5b.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0052
import Theorems.hex_83.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0053
import Theorems.hex_9f.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0054
import Theorems.hex_61.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0055
import Theorems.hex_e2.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0056
import Theorems.hex_30.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0057
import Theorems.hex_d0.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0058
import Theorems.hex_06.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0059
import Theorems.hex_d4.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0060
import Theorems.hex_72.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0061
import Theorems.hex_3f.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0062
import Theorems.hex_6a.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0063
import Theorems.hex_94.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0064
import Theorems.hex_63.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0065
import Theorems.hex_25.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0066
import Theorems.hex_a4.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0067
import Theorems.hex_73.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0068
import Theorems.hex_d3.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0069
import Theorems.hex_e4.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0070
import Theorems.hex_84.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0071
import Theorems.hex_6b.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0072
import Theorems.hex_e8.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0073
import Theorems.hex_7b.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0074
import Theorems.hex_80.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0075
import Theorems.hex_f9.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0076
import Theorems.hex_76.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0077
import Theorems.hex_02.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0078
import Theorems.hex_32.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0079
import Theorems.hex_e6.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0080
import Theorems.hex_21.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0081
import Theorems.hex_86.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0082
import Theorems.hex_e0.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0083
import Theorems.hex_c5.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0084
import Theorems.hex_33.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0085
import Theorems.hex_55.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0086
import Theorems.hex_86.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0087
import Theorems.hex_19.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0088
import Theorems.hex_79.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0089
import Theorems.hex_5e.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0090
import Theorems.hex_83.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0091
import Theorems.hex_5a.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0092
import Theorems.hex_f7.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0093
import Theorems.hex_0a.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0094
import Theorems.hex_34.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0095
import Theorems.hex_a9.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0096
import Theorems.hex_1d.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0097
import Theorems.hex_d4.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0098
import Theorems.hex_a0.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0099
import Theorems.hex_fa.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0100

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51520500 <= b) (hhi : b < 51521000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51520750 : b < 51520750 then
    if h_51520620 : b < 51520620 then
      if h_51520560 : b < 51520560 then
        if h_51520530 : b < 51520530 then
          if h_51520510 : b < 51520510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0051 b hb (by omega) (by omega)
          else
            if h_51520520 : b < 51520520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0052 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0053 b hb (by omega) (by omega)
        else
          if h_51520540 : b < 51520540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0054 b hb (by omega) (by omega)
          else
            if h_51520550 : b < 51520550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0055 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0056 b hb (by omega) (by omega)
      else
        if h_51520590 : b < 51520590 then
          if h_51520570 : b < 51520570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0057 b hb (by omega) (by omega)
          else
            if h_51520580 : b < 51520580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0058 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0059 b hb (by omega) (by omega)
        else
          if h_51520600 : b < 51520600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0060 b hb (by omega) (by omega)
          else
            if h_51520610 : b < 51520610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0061 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0062 b hb (by omega) (by omega)
    else
      if h_51520680 : b < 51520680 then
        if h_51520650 : b < 51520650 then
          if h_51520630 : b < 51520630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0063 b hb (by omega) (by omega)
          else
            if h_51520640 : b < 51520640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0064 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0065 b hb (by omega) (by omega)
        else
          if h_51520660 : b < 51520660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0066 b hb (by omega) (by omega)
          else
            if h_51520670 : b < 51520670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0067 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0068 b hb (by omega) (by omega)
      else
        if h_51520710 : b < 51520710 then
          if h_51520690 : b < 51520690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0069 b hb (by omega) (by omega)
          else
            if h_51520700 : b < 51520700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0070 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0071 b hb (by omega) (by omega)
        else
          if h_51520730 : b < 51520730 then
            if h_51520720 : b < 51520720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0072 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0073 b hb (by omega) (by omega)
          else
            if h_51520740 : b < 51520740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0074 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0075 b hb (by omega) (by omega)
  else
    if h_51520870 : b < 51520870 then
      if h_51520810 : b < 51520810 then
        if h_51520780 : b < 51520780 then
          if h_51520760 : b < 51520760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0076 b hb (by omega) (by omega)
          else
            if h_51520770 : b < 51520770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0077 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0078 b hb (by omega) (by omega)
        else
          if h_51520790 : b < 51520790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0079 b hb (by omega) (by omega)
          else
            if h_51520800 : b < 51520800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0080 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0081 b hb (by omega) (by omega)
      else
        if h_51520840 : b < 51520840 then
          if h_51520820 : b < 51520820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0082 b hb (by omega) (by omega)
          else
            if h_51520830 : b < 51520830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0083 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0084 b hb (by omega) (by omega)
        else
          if h_51520850 : b < 51520850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0085 b hb (by omega) (by omega)
          else
            if h_51520860 : b < 51520860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0086 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0087 b hb (by omega) (by omega)
    else
      if h_51520930 : b < 51520930 then
        if h_51520900 : b < 51520900 then
          if h_51520880 : b < 51520880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0088 b hb (by omega) (by omega)
          else
            if h_51520890 : b < 51520890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0089 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0090 b hb (by omega) (by omega)
        else
          if h_51520910 : b < 51520910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0091 b hb (by omega) (by omega)
          else
            if h_51520920 : b < 51520920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0092 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0093 b hb (by omega) (by omega)
      else
        if h_51520960 : b < 51520960 then
          if h_51520940 : b < 51520940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0094 b hb (by omega) (by omega)
          else
            if h_51520950 : b < 51520950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0095 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0096 b hb (by omega) (by omega)
        else
          if h_51520980 : b < 51520980 then
            if h_51520970 : b < 51520970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0097 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0098 b hb (by omega) (by omega)
          else
            if h_51520990 : b < 51520990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0099 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0100 b hb (by omega) (by omega)
