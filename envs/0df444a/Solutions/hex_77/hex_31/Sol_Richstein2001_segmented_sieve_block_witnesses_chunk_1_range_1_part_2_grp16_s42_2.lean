-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s42
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:36:09.773134+00:00
-- url     : https://prove2.me/submissions/5c542a79-79f3-4b42-be05-f526b50c1b2a

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_0c.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2051
import Theorems.hex_41.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2052
import Theorems.hex_48.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2053
import Theorems.hex_58.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2054
import Theorems.hex_e7.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2055
import Theorems.hex_a0.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2056
import Theorems.hex_06.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2057
import Theorems.hex_30.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2058
import Theorems.hex_3a.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2059
import Theorems.hex_c6.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2060
import Theorems.hex_dc.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2061
import Theorems.hex_43.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2062
import Theorems.hex_32.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2063
import Theorems.hex_52.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2064
import Theorems.hex_46.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2065
import Theorems.hex_82.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2066
import Theorems.hex_bc.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2067
import Theorems.hex_e6.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2068
import Theorems.hex_14.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2069
import Theorems.hex_5d.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2070
import Theorems.hex_98.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2071
import Theorems.hex_4e.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2072
import Theorems.hex_68.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2073
import Theorems.hex_ea.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2074
import Theorems.hex_1a.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2075
import Theorems.hex_62.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2076
import Theorems.hex_5f.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2077
import Theorems.hex_c3.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2078
import Theorems.hex_70.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2079
import Theorems.hex_99.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2080
import Theorems.hex_50.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2081
import Theorems.hex_44.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2082
import Theorems.hex_84.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2083
import Theorems.hex_01.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2084
import Theorems.hex_6d.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2085
import Theorems.hex_0c.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2086
import Theorems.hex_2b.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2087
import Theorems.hex_5e.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2088
import Theorems.hex_89.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2089
import Theorems.hex_48.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2090
import Theorems.hex_9f.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2091
import Theorems.hex_a8.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2092
import Theorems.hex_f1.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2093
import Theorems.hex_6c.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2094
import Theorems.hex_cf.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2095
import Theorems.hex_7f.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2096
import Theorems.hex_e3.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2097
import Theorems.hex_75.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2098
import Theorems.hex_74.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2099
import Theorems.hex_6d.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2100

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51620500 <= b) (hhi : b < 51621000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51620750 : b < 51620750 then
    if h_51620620 : b < 51620620 then
      if h_51620560 : b < 51620560 then
        if h_51620530 : b < 51620530 then
          if h_51620510 : b < 51620510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2051 b hb (by omega) (by omega)
          else
            if h_51620520 : b < 51620520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2052 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2053 b hb (by omega) (by omega)
        else
          if h_51620540 : b < 51620540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2054 b hb (by omega) (by omega)
          else
            if h_51620550 : b < 51620550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2055 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2056 b hb (by omega) (by omega)
      else
        if h_51620590 : b < 51620590 then
          if h_51620570 : b < 51620570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2057 b hb (by omega) (by omega)
          else
            if h_51620580 : b < 51620580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2058 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2059 b hb (by omega) (by omega)
        else
          if h_51620600 : b < 51620600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2060 b hb (by omega) (by omega)
          else
            if h_51620610 : b < 51620610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2061 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2062 b hb (by omega) (by omega)
    else
      if h_51620680 : b < 51620680 then
        if h_51620650 : b < 51620650 then
          if h_51620630 : b < 51620630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2063 b hb (by omega) (by omega)
          else
            if h_51620640 : b < 51620640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2064 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2065 b hb (by omega) (by omega)
        else
          if h_51620660 : b < 51620660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2066 b hb (by omega) (by omega)
          else
            if h_51620670 : b < 51620670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2067 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2068 b hb (by omega) (by omega)
      else
        if h_51620710 : b < 51620710 then
          if h_51620690 : b < 51620690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2069 b hb (by omega) (by omega)
          else
            if h_51620700 : b < 51620700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2070 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2071 b hb (by omega) (by omega)
        else
          if h_51620730 : b < 51620730 then
            if h_51620720 : b < 51620720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2072 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2073 b hb (by omega) (by omega)
          else
            if h_51620740 : b < 51620740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2074 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2075 b hb (by omega) (by omega)
  else
    if h_51620870 : b < 51620870 then
      if h_51620810 : b < 51620810 then
        if h_51620780 : b < 51620780 then
          if h_51620760 : b < 51620760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2076 b hb (by omega) (by omega)
          else
            if h_51620770 : b < 51620770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2077 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2078 b hb (by omega) (by omega)
        else
          if h_51620790 : b < 51620790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2079 b hb (by omega) (by omega)
          else
            if h_51620800 : b < 51620800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2080 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2081 b hb (by omega) (by omega)
      else
        if h_51620840 : b < 51620840 then
          if h_51620820 : b < 51620820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2082 b hb (by omega) (by omega)
          else
            if h_51620830 : b < 51620830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2083 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2084 b hb (by omega) (by omega)
        else
          if h_51620850 : b < 51620850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2085 b hb (by omega) (by omega)
          else
            if h_51620860 : b < 51620860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2086 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2087 b hb (by omega) (by omega)
    else
      if h_51620930 : b < 51620930 then
        if h_51620900 : b < 51620900 then
          if h_51620880 : b < 51620880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2088 b hb (by omega) (by omega)
          else
            if h_51620890 : b < 51620890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2089 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2090 b hb (by omega) (by omega)
        else
          if h_51620910 : b < 51620910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2091 b hb (by omega) (by omega)
          else
            if h_51620920 : b < 51620920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2092 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2093 b hb (by omega) (by omega)
      else
        if h_51620960 : b < 51620960 then
          if h_51620940 : b < 51620940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2094 b hb (by omega) (by omega)
          else
            if h_51620950 : b < 51620950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2095 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2096 b hb (by omega) (by omega)
        else
          if h_51620980 : b < 51620980 then
            if h_51620970 : b < 51620970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2097 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2098 b hb (by omega) (by omega)
          else
            if h_51620990 : b < 51620990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2099 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k2100 b hb (by omega) (by omega)
