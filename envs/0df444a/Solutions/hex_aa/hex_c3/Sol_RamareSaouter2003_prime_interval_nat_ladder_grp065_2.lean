-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp065
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:07.150299+00:00
-- url     : https://prove2.me/submissions/3adccf25-622d-4736-8d93-e4f5c7524a79

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_a7.hex_e5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03201
import Theorems.hex_4d.hex_3a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03202
import Theorems.hex_a6.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03203
import Theorems.hex_2b.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03204
import Theorems.hex_be.hex_ea.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03205
import Theorems.hex_e1.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03206
import Theorems.hex_0f.hex_d4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03207
import Theorems.hex_93.hex_9a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03208
import Theorems.hex_9a.hex_39.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03209
import Theorems.hex_b9.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03210
import Theorems.hex_40.hex_f9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03211
import Theorems.hex_15.hex_f3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03212
import Theorems.hex_b0.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03213
import Theorems.hex_61.hex_e5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03214
import Theorems.hex_be.hex_0d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03215
import Theorems.hex_06.hex_af.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03216
import Theorems.hex_4e.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03217
import Theorems.hex_45.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03218
import Theorems.hex_67.hex_38.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03219
import Theorems.hex_91.hex_42.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03220
import Theorems.hex_bf.hex_bf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03221
import Theorems.hex_04.hex_06.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03222
import Theorems.hex_d6.hex_90.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03223
import Theorems.hex_97.hex_68.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03224
import Theorems.hex_07.hex_a9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03225
import Theorems.hex_02.hex_56.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03226
import Theorems.hex_c6.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03227
import Theorems.hex_53.hex_01.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03228
import Theorems.hex_50.hex_6c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03229
import Theorems.hex_7f.hex_04.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03230
import Theorems.hex_1a.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03231
import Theorems.hex_2e.hex_a3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03232
import Theorems.hex_a3.hex_c7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03233
import Theorems.hex_7e.hex_31.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03234
import Theorems.hex_f7.hex_cb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03235
import Theorems.hex_2c.hex_58.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03236
import Theorems.hex_0b.hex_ed.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03237
import Theorems.hex_4b.hex_8b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03238
import Theorems.hex_e7.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03239
import Theorems.hex_32.hex_2b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03240
import Theorems.hex_f9.hex_de.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03241
import Theorems.hex_4e.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03242
import Theorems.hex_71.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03243
import Theorems.hex_4d.hex_94.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03244
import Theorems.hex_49.hex_55.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03245
import Theorems.hex_68.hex_ec.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03246
import Theorems.hex_d5.hex_8c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03247
import Theorems.hex_6b.hex_64.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03248
import Theorems.hex_83.hex_4c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03249
import Theorems.hex_c1.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03250

theorem solution (n : Nat)
    (hn : 24876889450507 < n) (hupper : n <= 28149319776593) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_26462568208057 : n ≤ 26462568208057 then
    if h_25625793080143 : n ≤ 25625793080143 then
      if h_25248564742361 : n ≤ 25248564742361 then
        if h_25062038103181 : n ≤ 25062038103181 then
          if h_24938453188349 : n ≤ 24938453188349 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03201 n (by omega) (by omega)
          else
            if h_25000169280221 : n ≤ 25000169280221 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03202 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03203 n (by omega) (by omega)
        else
          if h_25124060034961 : n ≤ 25124060034961 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03204 n (by omega) (by omega)
          else
            if h_25186235454791 : n ≤ 25186235454791 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03205 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03206 n (by omega) (by omega)
      else
        if h_25436479624163 : n ≤ 25436479624163 then
          if h_25311048278401 : n ≤ 25311048278401 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03207 n (by omega) (by omega)
          else
            if h_25373686444793 : n ≤ 25373686444793 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03208 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03209 n (by omega) (by omega)
        else
          if h_25499428199701 : n ≤ 25499428199701 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03210 n (by omega) (by omega)
          else
            if h_25562532556751 : n ≤ 25562532556751 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03211 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03212 n (by omega) (by omega)
    else
      if h_26008657430653 : n ≤ 26008657430653 then
        if h_25816515520249 : n ≤ 25816515520249 then
          if h_25689210156919 : n ≤ 25689210156919 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03213 n (by omega) (by omega)
          else
            if h_25752784174153 : n ≤ 25752784174153 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03214 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03215 n (by omega) (by omega)
        else
          if h_25880404584667 : n ≤ 25880404584667 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03216 n (by omega) (by omega)
          else
            if h_25944451757753 : n ≤ 25944451757753 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03217 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03218 n (by omega) (by omega)
      else
        if h_26202229375667 : n ≤ 26202229375667 then
          if h_26073021995663 : n ≤ 26073021995663 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03219 n (by omega) (by omega)
          else
            if h_26137545845951 : n ≤ 26137545845951 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03220 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03221 n (by omega) (by omega)
        else
          if h_26332077055483 : n ≤ 26332077055483 then
            if h_26267072980129 : n ≤ 26267072980129 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03222 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03223 n (by omega) (by omega)
          else
            if h_26397241998779 : n ≤ 26397241998779 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03224 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03225 n (by omega) (by omega)
  else
    if h_27259207733287 : n ≤ 27259207733287 then
      if h_26857934469071 : n ≤ 26857934469071 then
        if h_26659518428063 : n ≤ 26659518428063 then
          if h_26528056082441 : n ≤ 26528056082441 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03226 n (by omega) (by omega)
          else
            if h_26593706022119 : n ≤ 26593706022119 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03227 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03228 n (by omega) (by omega)
        else
          if h_26725493702363 : n ≤ 26725493702363 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03229 n (by omega) (by omega)
          else
            if h_26791632248033 : n ≤ 26791632248033 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03230 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03231 n (by omega) (by omega)
      else
        if h_27057827240501 : n ≤ 27057827240501 then
          if h_26924400770599 : n ≤ 26924400770599 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03232 n (by omega) (by omega)
          else
            if h_26991031558807 : n ≤ 26991031558807 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03233 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03234 n (by omega) (by omega)
        else
          if h_27124788223993 : n ≤ 27124788223993 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03235 n (by omega) (by omega)
          else
            if h_27191914918249 : n ≤ 27191914918249 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03236 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03237 n (by omega) (by omega)
    else
      if h_27666476254943 : n ≤ 27666476254943 then
        if h_27462087019669 : n ≤ 27462087019669 then
          if h_27326667080183 : n ≤ 27326667080183 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03238 n (by omega) (by omega)
          else
            if h_27394293371287 : n ≤ 27394293371287 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03239 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03240 n (by omega) (by omega)
        else
          if h_27530048439427 : n ≤ 27530048439427 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03241 n (by omega) (by omega)
          else
            if h_27598178045803 : n ≤ 27598178045803 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03242 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03243 n (by omega) (by omega)
      else
        if h_27872386676891 : n ≤ 27872386676891 then
          if h_27734943484181 : n ≤ 27734943484181 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03244 n (by omega) (by omega)
          else
            if h_27803580151747 : n ≤ 27803580151747 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03245 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03246 n (by omega) (by omega)
        else
          if h_28010510982581 : n ≤ 28010510982581 then
            if h_27941363480011 : n ≤ 27941363480011 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03247 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03248 n (by omega) (by omega)
          else
            if h_28079829606949 : n ≤ 28079829606949 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03249 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03250 n (by omega) (by omega)
