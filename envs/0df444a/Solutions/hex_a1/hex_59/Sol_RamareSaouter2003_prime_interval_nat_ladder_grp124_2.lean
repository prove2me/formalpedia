-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp124
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:33.688622+00:00
-- url     : https://prove2.me/submissions/af5a3da3-a2a5-46e3-8e60-b63d10694007

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_1c.hex_a6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06151
import Theorems.hex_4e.hex_35.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06152
import Theorems.hex_07.hex_65.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06153
import Theorems.hex_22.hex_6b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06154
import Theorems.hex_69.hex_bc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06155
import Theorems.hex_28.hex_cc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06156
import Theorems.hex_a5.hex_d2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06157
import Theorems.hex_23.hex_4a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06158
import Theorems.hex_58.hex_88.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06159
import Theorems.hex_7f.hex_dc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06160
import Theorems.hex_bc.hex_94.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06161
import Theorems.hex_9b.hex_d1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06162
import Theorems.hex_b7.hex_cd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06163
import Theorems.hex_76.hex_62.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06164
import Theorems.hex_25.hex_22.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06165
import Theorems.hex_4f.hex_bf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06166
import Theorems.hex_51.hex_95.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06167
import Theorems.hex_bb.hex_e8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06168
import Theorems.hex_fc.hex_e7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06169
import Theorems.hex_ff.hex_fb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06170
import Theorems.hex_01.hex_fd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06171
import Theorems.hex_1b.hex_1d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06172
import Theorems.hex_5d.hex_2b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06173
import Theorems.hex_d8.hex_4e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06174
import Theorems.hex_77.hex_da.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06175
import Theorems.hex_8b.hex_ef.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06176
import Theorems.hex_76.hex_68.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06177
import Theorems.hex_98.hex_65.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06178
import Theorems.hex_9d.hex_c8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06179
import Theorems.hex_e4.hex_b6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06180
import Theorems.hex_d2.hex_2d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06181
import Theorems.hex_aa.hex_46.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06182
import Theorems.hex_f6.hex_73.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06183
import Theorems.hex_0f.hex_07.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06184
import Theorems.hex_48.hex_21.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06185
import Theorems.hex_fc.hex_38.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06186
import Theorems.hex_e6.hex_bb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06187
import Theorems.hex_79.hex_f5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06188
import Theorems.hex_8b.hex_74.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06189
import Theorems.hex_93.hex_98.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06190
import Theorems.hex_30.hex_fc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06191
import Theorems.hex_7a.hex_58.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06192
import Theorems.hex_27.hex_c6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06193
import Theorems.hex_2f.hex_19.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06194
import Theorems.hex_8b.hex_10.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06195
import Theorems.hex_91.hex_88.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06196
import Theorems.hex_04.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06197
import Theorems.hex_1d.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06198
import Theorems.hex_b6.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06199
import Theorems.hex_24.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06200

theorem solution (n : Nat)
    (hn : 80348244495624299 < n) (hupper : n <= 92548121498906519) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_86232632838266429 : n ≤ 86232632838266429 then
    if h_83120932281033293 : n ≤ 83120932281033293 then
      if h_81722839144963193 : n ≤ 81722839144963193 then
        if h_81032631270576257 : n ≤ 81032631270576257 then
          if h_80575725254249803 : n ≤ 80575725254249803 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06151 n (by omega) (by omega)
          else
            if h_80803856752904057 : n ≤ 80803856752904057 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06152 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06153 n (by omega) (by omega)
        else
          if h_81262049598608237 : n ≤ 81262049598608237 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06154 n (by omega) (by omega)
          else
            if h_81492112524752399 : n ≤ 81492112524752399 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06155 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06156 n (by omega) (by omega)
      else
        if h_82418937312449971 : n ≤ 82418937312449971 then
          if h_81954219404304769 : n ≤ 81954219404304769 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06157 n (by omega) (by omega)
          else
            if h_82186253026395179 : n ≤ 82186253026395179 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06158 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06159 n (by omega) (by omega)
        else
          if h_82652284029572941 : n ≤ 82652284029572941 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06160 n (by omega) (by omega)
          else
            if h_82886272108176857 : n ≤ 82886272108176857 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06161 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06162 n (by omega) (by omega)
    else
      if h_84542928627709261 : n ≤ 84542928627709261 then
        if h_83828899633389109 : n ≤ 83828899633389109 then
          if h_83356241174155909 : n ≤ 83356241174155909 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06163 n (by omega) (by omega)
          else
            if h_83592244064872729 : n ≤ 83592244064872729 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06164 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06165 n (by omega) (by omega)
        else
          if h_84066239411216477 : n ≤ 84066239411216477 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06166 n (by omega) (by omega)
          else
            if h_84304243381749473 : n ≤ 84304243381749473 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06167 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06168 n (by omega) (by omega)
      else
        if h_85262990274017957 : n ≤ 85262990274017957 then
          if h_84782277382808149 : n ≤ 84782277382808149 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06169 n (by omega) (by omega)
          else
            if h_85022287514735047 : n ≤ 85022287514735047 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06170 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06171 n (by omega) (by omega)
        else
          if h_85746440738063173 : n ≤ 85746440738063173 then
            if h_85504367758693151 : n ≤ 85504367758693151 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06172 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06173 n (by omega) (by omega)
          else
            if h_85989194306851333 : n ≤ 85989194306851333 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06174 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06175 n (by omega) (by omega)
  else
    if h_89208390101533673 : n ≤ 89208390101533673 then
      if h_87707895089169059 : n ≤ 87707895089169059 then
        if h_86967131570530073 : n ≤ 86967131570530073 then
          if h_86476777163799247 : n ≤ 86476777163799247 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06176 n (by omega) (by omega)
          else
            if h_86721615303181933 : n ≤ 86721615303181933 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06177 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06178 n (by omega) (by omega)
        else
          if h_87213354644356211 : n ≤ 87213354644356211 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06179 n (by omega) (by omega)
          else
            if h_87460273536920881 : n ≤ 87460273536920881 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06180 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06181 n (by omega) (by omega)
      else
        if h_88454967440037889 : n ≤ 88454967440037889 then
          if h_87956213068290239 : n ≤ 87956213068290239 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06182 n (by omega) (by omega)
          else
            if h_88205240842124093 : n ≤ 88205240842124093 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06183 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06184 n (by omega) (by omega)
        else
          if h_88705405628227879 : n ≤ 88705405628227879 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06185 n (by omega) (by omega)
          else
            if h_88956528921566213 : n ≤ 88956528921566213 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06186 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06187 n (by omega) (by omega)
    else
      if h_90734563077808073 : n ≤ 90734563077808073 then
        if h_89968244819961007 : n ≤ 89968244819961007 then
          if h_89460959626501777 : n ≤ 89460959626501777 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06188 n (by omega) (by omega)
          else
            if h_89714240836030493 : n ≤ 89714240836030493 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06189 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06190 n (by omega) (by omega)
        else
          if h_90222968315664407 : n ≤ 90222968315664407 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06191 n (by omega) (by omega)
          else
            if h_90478392368247853 : n ≤ 90478392368247853 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06192 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06193 n (by omega) (by omega)
      else
        if h_91507406596059331 : n ≤ 91507406596059331 then
          if h_90991442190434399 : n ≤ 90991442190434399 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06194 n (by omega) (by omega)
          else
            if h_91249053528527329 : n ≤ 91249053528527329 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06195 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06196 n (by omega) (by omega)
        else
          if h_92026285848227803 : n ≤ 92026285848227803 then
            if h_91766471393967449 : n ≤ 91766471393967449 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06197 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06198 n (by omega) (by omega)
          else
            if h_92286834534737911 : n ≤ 92286834534737911 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06199 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06200 n (by omega) (by omega)
