-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp083
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:13:32.242592+00:00
-- url     : https://prove2.me/submissions/ade231f4-2044-4362-9a77-5584a190b901

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_cd.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04101
import Theorems.hex_6c.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04102
import Theorems.hex_6e.hex_30.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04103
import Theorems.hex_6b.hex_6f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04104
import Theorems.hex_cc.hex_9e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04105
import Theorems.hex_cc.hex_16.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04106
import Theorems.hex_11.hex_2f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04107
import Theorems.hex_33.hex_a9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04108
import Theorems.hex_7a.hex_87.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04109
import Theorems.hex_ac.hex_31.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04110
import Theorems.hex_0d.hex_b7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04111
import Theorems.hex_81.hex_8c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04112
import Theorems.hex_74.hex_1b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04113
import Theorems.hex_96.hex_8a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04114
import Theorems.hex_89.hex_72.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04115
import Theorems.hex_96.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04116
import Theorems.hex_0f.hex_da.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04117
import Theorems.hex_fd.hex_8e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04118
import Theorems.hex_cd.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04119
import Theorems.hex_f1.hex_83.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04120
import Theorems.hex_fd.hex_92.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04121
import Theorems.hex_39.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04122
import Theorems.hex_d5.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04123
import Theorems.hex_ea.hex_45.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04124
import Theorems.hex_f3.hex_5c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04125
import Theorems.hex_92.hex_60.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04126
import Theorems.hex_88.hex_b0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04127
import Theorems.hex_a7.hex_ce.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04128
import Theorems.hex_41.hex_03.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04129
import Theorems.hex_95.hex_d1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04130
import Theorems.hex_c5.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04131
import Theorems.hex_66.hex_2b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04132
import Theorems.hex_c4.hex_97.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04133
import Theorems.hex_eb.hex_09.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04134
import Theorems.hex_64.hex_df.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04135
import Theorems.hex_bb.hex_d6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04136
import Theorems.hex_5b.hex_6f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04137
import Theorems.hex_da.hex_74.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04138
import Theorems.hex_b2.hex_20.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04139
import Theorems.hex_bb.hex_9e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04140
import Theorems.hex_4e.hex_0b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04141
import Theorems.hex_a0.hex_96.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04142
import Theorems.hex_d8.hex_8e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04143
import Theorems.hex_42.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04144
import Theorems.hex_66.hex_a5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04145
import Theorems.hex_28.hex_1f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04146
import Theorems.hex_da.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04147
import Theorems.hex_61.hex_4f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04148
import Theorems.hex_25.hex_90.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04149
import Theorems.hex_2c.hex_76.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04150

theorem solution (n : Nat)
    (hn : 244566045604369 < n) (hupper : n <= 281681085386551) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_262468786757809 : n ≤ 262468786757809 then
    if h_253001615553581 : n ≤ 253001615553581 then
      if h_248748207495769 : n ≤ 248748207495769 then
        if h_246648203861929 : n ≤ 246648203861929 then
          if h_245258198519953 : n ≤ 245258198519953 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04101 n (by omega) (by omega)
          else
            if h_245952113870777 : n ≤ 245952113870777 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04102 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04103 n (by omega) (by omega)
        else
          if h_247346472225949 : n ≤ 247346472225949 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04104 n (by omega) (by omega)
          else
            if h_248046766832167 : n ≤ 248046766832167 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04105 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04106 n (by omega) (by omega)
      else
        if h_250866302722913 : n ≤ 250866302722913 then
          if h_249452474188523 : n ≤ 249452474188523 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04107 n (by omega) (by omega)
          else
            if h_250158493405297 : n ≤ 250158493405297 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04108 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04109 n (by omega) (by omega)
        else
          if h_251575746170093 : n ≤ 251575746170093 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04110 n (by omega) (by omega)
          else
            if h_252287685020123 : n ≤ 252287685020123 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04111 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04112 n (by omega) (by omega)
    else
      if h_257327587363541 : n ≤ 257327587363541 then
        if h_255156104471267 : n ≤ 255156104471267 then
          if h_253717733535457 : n ≤ 253717733535457 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04113 n (by omega) (by omega)
          else
            if h_254435980315147 : n ≤ 254435980315147 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04114 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04115 n (by omega) (by omega)
        else
          if h_255878078256433 : n ≤ 255878078256433 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04116 n (by omega) (by omega)
          else
            if h_256602193292299 : n ≤ 256602193292299 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04117 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04118 n (by omega) (by omega)
      else
        if h_259518292847161 : n ≤ 259518292847161 then
          if h_258055549169129 : n ≤ 258055549169129 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04119 n (by omega) (by omega)
          else
            if h_258786147197861 : n ≤ 258786147197861 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04120 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04121 n (by omega) (by omega)
        else
          if h_260989403968913 : n ≤ 260989403968913 then
            if h_260252634755849 : n ≤ 260252634755849 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04122 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04123 n (by omega) (by omega)
          else
            if h_261727828371523 : n ≤ 261727828371523 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04124 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04125 n (by omega) (by omega)
  else
    if h_271521400397603 : n ≤ 271521400397603 then
      if h_266955779028073 : n ≤ 266955779028073 then
        if h_264703738750069 : n ≤ 264703738750069 then
          if h_263211863870777 : n ≤ 263211863870777 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04126 n (by omega) (by omega)
          else
            if h_263956477411189 : n ≤ 263956477411189 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04127 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04128 n (by omega) (by omega)
        else
          if h_265452119844473 : n ≤ 265452119844473 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04129 n (by omega) (by omega)
          else
            if h_266202700964891 : n ≤ 266202700964891 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04130 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04131 n (by omega) (by omega)
      else
        if h_269228286878269 : n ≤ 269228286878269 then
          if h_267710836869823 : n ≤ 267710836869823 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04132 n (by omega) (by omega)
          else
            if h_268468567376957 : n ≤ 268468567376957 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04133 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04134 n (by omega) (by omega)
        else
          if h_269990492846461 : n ≤ 269990492846461 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04135 n (by omega) (by omega)
          else
            if h_270754895135423 : n ≤ 270754895135423 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04136 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04137 n (by omega) (by omega)
    else
      if h_276164219716117 : n ≤ 276164219716117 then
        if h_273832578188401 : n ≤ 273832578188401 then
          if h_272289945502807 : n ≤ 272289945502807 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04138 n (by omega) (by omega)
          else
            if h_273059873719499 : n ≤ 273059873719499 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04139 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04140 n (by omega) (by omega)
        else
          if h_274607334297577 : n ≤ 274607334297577 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04141 n (by omega) (by omega)
          else
            if h_275384546384771 : n ≤ 275384546384771 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04142 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04143 n (by omega) (by omega)
      else
        if h_278515057424507 : n ≤ 278515057424507 then
          if h_276945659666323 : n ≤ 276945659666323 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04144 n (by omega) (by omega)
          else
            if h_277729270683973 : n ≤ 277729270683973 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04145 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04146 n (by omega) (by omega)
        else
          if h_280093139667161 : n ≤ 280093139667161 then
            if h_279303457103221 : n ≤ 279303457103221 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04147 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04148 n (by omega) (by omega)
          else
            if h_280886115432019 : n ≤ 280886115432019 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04149 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04150 n (by omega) (by omega)
