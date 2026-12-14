-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_s40
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:11:04.139338+00:00
-- url     : https://prove2.me/submissions/48c14132-6394-44c8-89e5-08f7367bf04d

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_9c.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1951
import Theorems.hex_21.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1952
import Theorems.hex_d4.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1953
import Theorems.hex_87.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1954
import Theorems.hex_ad.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1955
import Theorems.hex_26.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1956
import Theorems.hex_22.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1957
import Theorems.hex_9a.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1958
import Theorems.hex_a9.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1959
import Theorems.hex_72.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1960
import Theorems.hex_88.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1961
import Theorems.hex_72.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1962
import Theorems.hex_fc.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1963
import Theorems.hex_43.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1964
import Theorems.hex_7b.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1965
import Theorems.hex_b0.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1966
import Theorems.hex_3e.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1967
import Theorems.hex_38.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1968
import Theorems.hex_5a.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1969
import Theorems.hex_a8.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1970
import Theorems.hex_76.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1971
import Theorems.hex_d9.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1972
import Theorems.hex_30.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1973
import Theorems.hex_6d.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1974
import Theorems.hex_96.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1975
import Theorems.hex_a6.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1976
import Theorems.hex_63.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1977
import Theorems.hex_81.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1978
import Theorems.hex_69.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1979
import Theorems.hex_f4.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1980
import Theorems.hex_26.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1981
import Theorems.hex_90.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1982
import Theorems.hex_52.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1983
import Theorems.hex_70.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1984
import Theorems.hex_5b.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1985
import Theorems.hex_e8.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1986
import Theorems.hex_45.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1987
import Theorems.hex_5f.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1988
import Theorems.hex_3c.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1989
import Theorems.hex_8e.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1990
import Theorems.hex_dd.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1991
import Theorems.hex_4e.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1992
import Theorems.hex_ea.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1993
import Theorems.hex_a8.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1994
import Theorems.hex_03.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1995
import Theorems.hex_c4.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1996
import Theorems.hex_e4.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1997
import Theorems.hex_14.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1998
import Theorems.hex_0b.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1999
import Theorems.hex_95.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2000

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51299500 <= b) (hhi : b < 51300000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51299750 : b < 51299750 then
    if h_51299620 : b < 51299620 then
      if h_51299560 : b < 51299560 then
        if h_51299530 : b < 51299530 then
          if h_51299510 : b < 51299510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1951 b hb (by omega) (by omega)
          else
            if h_51299520 : b < 51299520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1952 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1953 b hb (by omega) (by omega)
        else
          if h_51299540 : b < 51299540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1954 b hb (by omega) (by omega)
          else
            if h_51299550 : b < 51299550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1955 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1956 b hb (by omega) (by omega)
      else
        if h_51299590 : b < 51299590 then
          if h_51299570 : b < 51299570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1957 b hb (by omega) (by omega)
          else
            if h_51299580 : b < 51299580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1958 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1959 b hb (by omega) (by omega)
        else
          if h_51299600 : b < 51299600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1960 b hb (by omega) (by omega)
          else
            if h_51299610 : b < 51299610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1961 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1962 b hb (by omega) (by omega)
    else
      if h_51299680 : b < 51299680 then
        if h_51299650 : b < 51299650 then
          if h_51299630 : b < 51299630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1963 b hb (by omega) (by omega)
          else
            if h_51299640 : b < 51299640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1964 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1965 b hb (by omega) (by omega)
        else
          if h_51299660 : b < 51299660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1966 b hb (by omega) (by omega)
          else
            if h_51299670 : b < 51299670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1967 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1968 b hb (by omega) (by omega)
      else
        if h_51299710 : b < 51299710 then
          if h_51299690 : b < 51299690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1969 b hb (by omega) (by omega)
          else
            if h_51299700 : b < 51299700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1970 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1971 b hb (by omega) (by omega)
        else
          if h_51299730 : b < 51299730 then
            if h_51299720 : b < 51299720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1972 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1973 b hb (by omega) (by omega)
          else
            if h_51299740 : b < 51299740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1974 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1975 b hb (by omega) (by omega)
  else
    if h_51299870 : b < 51299870 then
      if h_51299810 : b < 51299810 then
        if h_51299780 : b < 51299780 then
          if h_51299760 : b < 51299760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1976 b hb (by omega) (by omega)
          else
            if h_51299770 : b < 51299770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1977 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1978 b hb (by omega) (by omega)
        else
          if h_51299790 : b < 51299790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1979 b hb (by omega) (by omega)
          else
            if h_51299800 : b < 51299800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1980 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1981 b hb (by omega) (by omega)
      else
        if h_51299840 : b < 51299840 then
          if h_51299820 : b < 51299820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1982 b hb (by omega) (by omega)
          else
            if h_51299830 : b < 51299830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1983 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1984 b hb (by omega) (by omega)
        else
          if h_51299850 : b < 51299850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1985 b hb (by omega) (by omega)
          else
            if h_51299860 : b < 51299860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1986 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1987 b hb (by omega) (by omega)
    else
      if h_51299930 : b < 51299930 then
        if h_51299900 : b < 51299900 then
          if h_51299880 : b < 51299880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1988 b hb (by omega) (by omega)
          else
            if h_51299890 : b < 51299890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1989 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1990 b hb (by omega) (by omega)
        else
          if h_51299910 : b < 51299910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1991 b hb (by omega) (by omega)
          else
            if h_51299920 : b < 51299920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1992 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1993 b hb (by omega) (by omega)
      else
        if h_51299960 : b < 51299960 then
          if h_51299940 : b < 51299940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1994 b hb (by omega) (by omega)
          else
            if h_51299950 : b < 51299950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1995 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1996 b hb (by omega) (by omega)
        else
          if h_51299980 : b < 51299980 then
            if h_51299970 : b < 51299970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1997 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1998 b hb (by omega) (by omega)
          else
            if h_51299990 : b < 51299990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k1999 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2000 b hb (by omega) (by omega)
