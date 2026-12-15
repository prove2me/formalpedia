-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp104
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:55.485357+00:00
-- url     : https://prove2.me/submissions/6e8242b4-275d-45d0-98cb-5e82e2d6a99a

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_c5.hex_86.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05151
import Theorems.hex_56.hex_05.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05152
import Theorems.hex_56.hex_d9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05153
import Theorems.hex_34.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05154
import Theorems.hex_c2.hex_27.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05155
import Theorems.hex_07.hex_ef.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05156
import Theorems.hex_63.hex_22.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05157
import Theorems.hex_99.hex_25.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05158
import Theorems.hex_f3.hex_71.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05159
import Theorems.hex_e6.hex_b4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05160
import Theorems.hex_6c.hex_d7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05161
import Theorems.hex_f0.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05162
import Theorems.hex_59.hex_70.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05163
import Theorems.hex_62.hex_cf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05164
import Theorems.hex_fb.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05165
import Theorems.hex_3f.hex_3b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05166
import Theorems.hex_77.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05167
import Theorems.hex_59.hex_e9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05168
import Theorems.hex_89.hex_d1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05169
import Theorems.hex_3d.hex_ff.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05170
import Theorems.hex_62.hex_79.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05171
import Theorems.hex_68.hex_a1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05172
import Theorems.hex_09.hex_e3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05173
import Theorems.hex_a3.hex_85.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05174
import Theorems.hex_c0.hex_7b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05175
import Theorems.hex_2e.hex_f9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05176
import Theorems.hex_f5.hex_92.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05177
import Theorems.hex_91.hex_72.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05178
import Theorems.hex_25.hex_25.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05179
import Theorems.hex_71.hex_d3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05180
import Theorems.hex_88.hex_42.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05181
import Theorems.hex_2b.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05182
import Theorems.hex_ff.hex_c4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05183
import Theorems.hex_48.hex_fe.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05184
import Theorems.hex_b9.hex_31.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05185
import Theorems.hex_cb.hex_12.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05186
import Theorems.hex_ec.hex_9a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05187
import Theorems.hex_35.hex_1b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05188
import Theorems.hex_4f.hex_4a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05189
import Theorems.hex_bb.hex_c9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05190
import Theorems.hex_61.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05191
import Theorems.hex_0c.hex_04.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05192
import Theorems.hex_c3.hex_f2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05193
import Theorems.hex_0a.hex_2c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05194
import Theorems.hex_37.hex_70.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05195
import Theorems.hex_97.hex_1e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05196
import Theorems.hex_ec.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05197
import Theorems.hex_3a.hex_42.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05198
import Theorems.hex_66.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05199
import Theorems.hex_ed.hex_e2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05200

theorem solution (n : Nat)
    (hn : 4755668462802073 < n) (hupper : n <= 5477696691841147) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_5103921580248791 : n ≤ 5103921580248791 then
    if h_4919762228742619 : n ≤ 4919762228742619 then
      if h_4837015101814531 : n ≤ 4837015101814531 then
        if h_4796170234199251 : n ≤ 4796170234199251 then
          if h_4769130816340897 : n ≤ 4769130816340897 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05151 n (by omega) (by omega)
          else
            if h_4782630458643043 : n ≤ 4782630458643043 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05152 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05153 n (by omega) (by omega)
        else
          if h_4809747591493357 : n ≤ 4809747591493357 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05154 n (by omega) (by omega)
          else
            if h_4823364980069323 : n ≤ 4823364980069323 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05155 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05156 n (by omega) (by omega)
      else
        if h_4878214335968531 : n ≤ 4878214335968531 then
          if h_4850710151318963 : n ≤ 4850710151318963 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05157 n (by omega) (by omega)
          else
            if h_4864441850596561 : n ≤ 4864441850596561 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05158 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05159 n (by omega) (by omega)
        else
          if h_4892024474139377 : n ≤ 4892024474139377 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05160 n (by omega) (by omega)
          else
            if h_4905872901518249 : n ≤ 4905872901518249 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05161 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05162 n (by omega) (by omega)
    else
      if h_5003918495645899 : n ≤ 5003918495645899 then
        if h_4961662954955281 : n ≤ 4961662954955281 then
          if h_4933691276032711 : n ≤ 4933691276032711 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05163 n (by omega) (by omega)
          else
            if h_4947656188366477 : n ≤ 4947656188366477 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05164 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05165 n (by omega) (by omega)
        else
          if h_4975704339160883 : n ≤ 4975704339160883 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05166 n (by omega) (by omega)
          else
            if h_4989790993641227 : n ≤ 4989790993641227 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05167 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05168 n (by omega) (by omega)
      else
        if h_5046536198381719 : n ≤ 5046536198381719 then
          if h_5018083112380333 : n ≤ 5018083112380333 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05169 n (by omega) (by omega)
          else
            if h_5032289599212517 : n ≤ 5032289599212517 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05170 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05171 n (by omega) (by omega)
        else
          if h_5075145092207261 : n ≤ 5075145092207261 then
            if h_5060820999729401 : n ≤ 5060820999729401 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05172 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05173 n (by omega) (by omega)
          else
            if h_5089512538824521 : n ≤ 5089512538824521 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05174 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05175 n (by omega) (by omega)
  else
    if h_5280044022670409 : n ≤ 5280044022670409 then
      if h_5191234127984573 : n ≤ 5191234127984573 then
        if h_5147393314723739 : n ≤ 5147393314723739 then
          if h_5118370446929023 : n ≤ 5118370446929023 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05176 n (by omega) (by omega)
          else
            if h_5132860951097213 : n ≤ 5132860951097213 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05177 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05178 n (by omega) (by omega)
        else
          if h_5161966336238359 : n ≤ 5161966336238359 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05179 n (by omega) (by omega)
          else
            if h_5176580820577853 : n ≤ 5176580820577853 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05180 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05181 n (by omega) (by omega)
      else
        if h_5235451581755741 : n ≤ 5235451581755741 then
          if h_5205931953101557 : n ≤ 5205931953101557 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05182 n (by omega) (by omega)
          else
            if h_5220671362943767 : n ≤ 5220671362943767 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05183 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05184 n (by omega) (by omega)
        else
          if h_5250274135813349 : n ≤ 5250274135813349 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05185 n (by omega) (by omega)
          else
            if h_5265137816922623 : n ≤ 5265137816922623 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05186 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05187 n (by omega) (by omega)
    else
      if h_5370366619570951 : n ≤ 5370366619570951 then
        if h_5325012078897359 : n ≤ 5325012078897359 then
          if h_5294993270850553 : n ≤ 5294993270850553 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05188 n (by omega) (by omega)
          else
            if h_5309980407674707 : n ≤ 5309980407674707 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05189 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05190 n (by omega) (by omega)
        else
          if h_5340088384354657 : n ≤ 5340088384354657 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05191 n (by omega) (by omega)
          else
            if h_5355207220096729 : n ≤ 5355207220096729 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05192 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05193 n (by omega) (by omega)
      else
        if h_5416108379394943 : n ≤ 5416108379394943 then
          if h_5385571380818231 : n ≤ 5385571380818231 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05194 n (by omega) (by omega)
          else
            if h_5400817184812633 : n ≤ 5400817184812633 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05195 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05196 n (by omega) (by omega)
        else
          if h_5446813327101863 : n ≤ 5446813327101863 then
            if h_5431435924656739 : n ≤ 5431435924656739 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05197 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05198 n (by omega) (by omega)
          else
            if h_5462231531271199 : n ≤ 5462231531271199 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05199 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05200 n (by omega) (by omega)
