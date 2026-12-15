-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp002
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:12:54.251439+00:00
-- url     : https://prove2.me/submissions/27cc11dd-0414-4b64-b3a1-57d4f5e22a2f

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_79.hex_92.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00051
import Theorems.hex_73.hex_fc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00052
import Theorems.hex_d4.hex_ed.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00053
import Theorems.hex_20.hex_b0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00054
import Theorems.hex_00.hex_50.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00055
import Theorems.hex_78.hex_3a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00056
import Theorems.hex_dc.hex_5b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00057
import Theorems.hex_f8.hex_26.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00058
import Theorems.hex_42.hex_1d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00059
import Theorems.hex_2f.hex_0e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00060
import Theorems.hex_78.hex_a7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00061
import Theorems.hex_f0.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00062
import Theorems.hex_0e.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00063
import Theorems.hex_47.hex_50.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00064
import Theorems.hex_9d.hex_d7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00065
import Theorems.hex_a8.hex_7c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00066
import Theorems.hex_8f.hex_02.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00067
import Theorems.hex_10.hex_8f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00068
import Theorems.hex_e7.hex_f2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00069
import Theorems.hex_fa.hex_a8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00070
import Theorems.hex_61.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00071
import Theorems.hex_5f.hex_a8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00072
import Theorems.hex_3b.hex_07.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00073
import Theorems.hex_b0.hex_d1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00074
import Theorems.hex_ae.hex_9d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00075
import Theorems.hex_f8.hex_2f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00076
import Theorems.hex_92.hex_d6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00077
import Theorems.hex_18.hex_35.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00078
import Theorems.hex_a5.hex_f9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00079
import Theorems.hex_61.hex_3c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00080
import Theorems.hex_72.hex_94.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00081
import Theorems.hex_93.hex_3e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00082
import Theorems.hex_07.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00083
import Theorems.hex_3a.hex_eb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00084
import Theorems.hex_a7.hex_3e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00085
import Theorems.hex_14.hex_89.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00086
import Theorems.hex_c4.hex_49.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00087
import Theorems.hex_39.hex_5c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00088
import Theorems.hex_88.hex_6f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00089
import Theorems.hex_b7.hex_04.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00090
import Theorems.hex_a5.hex_51.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00091
import Theorems.hex_c4.hex_90.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00092
import Theorems.hex_a8.hex_07.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00093
import Theorems.hex_7a.hex_1a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00094
import Theorems.hex_22.hex_6b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00095
import Theorems.hex_31.hex_52.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00096
import Theorems.hex_e8.hex_dc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00097
import Theorems.hex_e8.hex_a9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00098
import Theorems.hex_af.hex_1e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00099
import Theorems.hex_26.hex_0b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00100

theorem solution (n : Nat)
    (hn : 11947020167 < n) (hupper : n <= 13313012261) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_12610692923 : n ≤ 12610692923 then
    if h_12260903003 : n ≤ 12260903003 then
      if h_12102897629 : n ≤ 12102897629 then
        if h_12024694751 : n ≤ 12024694751 then
          if h_11972853197 : n ≤ 11972853197 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00051 n (by omega) (by omega)
          else
            if h_11998744697 : n ≤ 11998744697 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00052 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00053 n (by omega) (by omega)
        else
          if h_12050703499 : n ≤ 12050703499 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00054 n (by omega) (by omega)
          else
            if h_12076771081 : n ≤ 12076771081 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00055 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00056 n (by omega) (by omega)
      else
        if h_12181632409 : n ≤ 12181632409 then
          if h_12129083287 : n ≤ 12129083287 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00057 n (by omega) (by omega)
          else
            if h_12155328197 : n ≤ 12155328197 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00058 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00059 n (by omega) (by omega)
        else
          if h_12207996217 : n ≤ 12207996217 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00060 n (by omega) (by omega)
          else
            if h_12234419711 : n ≤ 12234419711 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00061 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00062 n (by omega) (by omega)
    else
      if h_12421066633 : n ≤ 12421066633 then
        if h_12340713107 : n ≤ 12340713107 then
          if h_12287446181 : n ≤ 12287446181 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00063 n (by omega) (by omega)
          else
            if h_12314049533 : n ≤ 12314049533 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00064 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00065 n (by omega) (by omega)
        else
          if h_12367437037 : n ≤ 12367437037 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00066 n (by omega) (by omega)
          else
            if h_12394221491 : n ≤ 12394221491 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00067 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00068 n (by omega) (by omega)
      else
        if h_12501967319 : n ≤ 12501967319 then
          if h_12447972517 : n ≤ 12447972517 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00069 n (by omega) (by omega)
          else
            if h_12474939401 : n ≤ 12474939401 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00070 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00071 n (by omega) (by omega)
        else
          if h_12556207099 : n ≤ 12556207099 then
            if h_12529056541 : n ≤ 12529056541 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00072 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00073 n (by omega) (by omega)
          else
            if h_12583419137 : n ≤ 12583419137 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00074 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00075 n (by omega) (by omega)
  else
    if h_12942841669 : n ≤ 12942841669 then
      if h_12775638649 : n ≤ 12775638649 then
        if h_12692885567 : n ≤ 12692885567 then
          if h_12638028443 : n ≤ 12638028443 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00076 n (by omega) (by omega)
          else
            if h_12665425891 : n ≤ 12665425891 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00077 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00078 n (by omega) (by omega)
        else
          if h_12720407501 : n ≤ 12720407501 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00079 n (by omega) (by omega)
          else
            if h_12747991819 : n ≤ 12747991819 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00080 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00081 n (by omega) (by omega)
      else
        if h_12858956057 : n ≤ 12858956057 then
          if h_12803348237 : n ≤ 12803348237 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00082 n (by omega) (by omega)
          else
            if h_12831120647 : n ≤ 12831120647 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00083 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00084 n (by omega) (by omega)
        else
          if h_12886854553 : n ≤ 12886854553 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00085 n (by omega) (by omega)
          else
            if h_12914816417 : n ≤ 12914816417 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00086 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00087 n (by omega) (by omega)
    else
      if h_13112334049 : n ≤ 13112334049 then
        if h_13027299713 : n ≤ 13027299713 then
          if h_12970930559 : n ≤ 12970930559 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00088 n (by omega) (by omega)
          else
            if h_12999083183 : n ≤ 12999083183 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00089 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00090 n (by omega) (by omega)
        else
          if h_13055580289 : n ≤ 13055580289 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00091 n (by omega) (by omega)
          else
            if h_13083925039 : n ≤ 13083925039 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00092 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00093 n (by omega) (by omega)
      else
        if h_13197948889 : n ≤ 13197948889 then
          if h_13140807661 : n ≤ 13140807661 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00094 n (by omega) (by omega)
          else
            if h_13169345857 : n ≤ 13169345857 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00095 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00096 n (by omega) (by omega)
        else
          if h_13255350037 : n ≤ 13255350037 then
            if h_13226616899 : n ≤ 13226616899 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00097 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00098 n (by omega) (by omega)
          else
            if h_13284148439 : n ≤ 13284148439 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00099 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00100 n (by omega) (by omega)
