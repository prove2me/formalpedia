-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp025
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:46.103945+00:00
-- url     : https://prove2.me/submissions/f0aad184-678f-4b1a-90b7-dd50e71d922c

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_aa.hex_87.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01201
import Theorems.hex_ac.hex_04.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01202
import Theorems.hex_0c.hex_6f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01203
import Theorems.hex_92.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01204
import Theorems.hex_2d.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01205
import Theorems.hex_4c.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01206
import Theorems.hex_cf.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01207
import Theorems.hex_21.hex_af.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01208
import Theorems.hex_4f.hex_59.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01209
import Theorems.hex_47.hex_fc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01210
import Theorems.hex_ab.hex_1d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01211
import Theorems.hex_ee.hex_a0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01212
import Theorems.hex_1e.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01213
import Theorems.hex_c8.hex_aa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01214
import Theorems.hex_75.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01215
import Theorems.hex_ae.hex_52.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01216
import Theorems.hex_26.hex_58.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01217
import Theorems.hex_a2.hex_41.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01218
import Theorems.hex_bd.hex_32.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01219
import Theorems.hex_c7.hex_7c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01220
import Theorems.hex_dc.hex_4f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01221
import Theorems.hex_77.hex_00.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01222
import Theorems.hex_3d.hex_48.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01223
import Theorems.hex_74.hex_43.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01224
import Theorems.hex_f3.hex_32.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01225
import Theorems.hex_96.hex_8c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01226
import Theorems.hex_97.hex_84.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01227
import Theorems.hex_57.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01228
import Theorems.hex_82.hex_cc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01229
import Theorems.hex_d1.hex_a1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01230
import Theorems.hex_e3.hex_0a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01231
import Theorems.hex_69.hex_70.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01232
import Theorems.hex_c7.hex_cd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01233
import Theorems.hex_23.hex_b1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01234
import Theorems.hex_82.hex_35.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01235
import Theorems.hex_4a.hex_b1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01236
import Theorems.hex_93.hex_b7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01237
import Theorems.hex_cc.hex_9f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01238
import Theorems.hex_ce.hex_dd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01239
import Theorems.hex_fe.hex_84.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01240
import Theorems.hex_14.hex_5d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01241
import Theorems.hex_ae.hex_84.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01242
import Theorems.hex_3e.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01243
import Theorems.hex_36.hex_bb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01244
import Theorems.hex_f1.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01245
import Theorems.hex_7b.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01246
import Theorems.hex_86.hex_6e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01247
import Theorems.hex_30.hex_2f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01248
import Theorems.hex_bd.hex_8d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01249
import Theorems.hex_6d.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01250

theorem solution (n : Nat)
    (hn : 166837303537 < n) (hupper : n <= 189054413519) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_177595557169 : n ≤ 177595557169 then
    if h_171916626943 : n ≤ 171916626943 then
      if h_169357746853 : n ≤ 169357746853 then
        if h_168092757311 : n ≤ 168092757311 then
          if h_167254733057 : n ≤ 167254733057 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01201 n (by omega) (by omega)
          else
            if h_167673216761 : n ≤ 167673216761 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01202 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01203 n (by omega) (by omega)
        else
          if h_168513357391 : n ≤ 168513357391 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01204 n (by omega) (by omega)
          else
            if h_168935019607 : n ≤ 168935019607 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01205 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01206 n (by omega) (by omega)
      else
        if h_170632345537 : n ≤ 170632345537 then
          if h_169781541751 : n ≤ 169781541751 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01207 n (by omega) (by omega)
          else
            if h_170206407089 : n ≤ 170206407089 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01208 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01209 n (by omega) (by omega)
        else
          if h_171059359843 : n ≤ 171059359843 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01210 n (by omega) (by omega)
          else
            if h_171487452709 : n ≤ 171487452709 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01211 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01212 n (by omega) (by omega)
    else
      if h_174514535101 : n ≤ 174514535101 then
        if h_173210665073 : n ≤ 173210665073 then
          if h_172346885209 : n ≤ 172346885209 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01213 n (by omega) (by omega)
          else
            if h_172778230351 : n ≤ 172778230351 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01214 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01215 n (by omega) (by omega)
        else
          if h_173644192291 : n ≤ 173644192291 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01216 n (by omega) (by omega)
          else
            if h_174078814727 : n ≤ 174078814727 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01217 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01218 n (by omega) (by omega)
      else
        if h_175828312103 : n ≤ 175828312103 then
          if h_174951356243 : n ≤ 174951356243 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01219 n (by omega) (by omega)
          else
            if h_175389280919 : n ≤ 175389280919 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01220 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01221 n (by omega) (by omega)
        else
          if h_176709704861 : n ≤ 176709704861 then
            if h_176268452461 : n ≤ 176268452461 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01222 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01223 n (by omega) (by omega)
          else
            if h_177152072171 : n ≤ 177152072171 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01224 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01225 n (by omega) (by omega)
  else
    if h_183005605963 : n ≤ 183005605963 then
      if h_180280100059 : n ≤ 180280100059 then
        if h_178932747281 : n ≤ 178932747281 then
          if h_178040162827 : n ≤ 178040162827 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01226 n (by omega) (by omega)
          else
            if h_178485891959 : n ≤ 178485891959 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01227 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01228 n (by omega) (by omega)
        else
          if h_179380731889 : n ≤ 179380731889 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01229 n (by omega) (by omega)
          else
            if h_179829848537 : n ≤ 179829848537 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01230 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01231 n (by omega) (by omega)
      else
        if h_181637693473 : n ≤ 181637693473 then
          if h_180731489473 : n ≤ 180731489473 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01232 n (by omega) (by omega)
          else
            if h_181184019659 : n ≤ 181184019659 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01233 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01234 n (by omega) (by omega)
        else
          if h_182092513871 : n ≤ 182092513871 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01235 n (by omega) (by omega)
          else
            if h_182548483757 : n ≤ 182548483757 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01236 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01237 n (by omega) (by omega)
    else
      if h_185772705571 : n ≤ 185772705571 then
        if h_184383916693 : n ≤ 184383916693 then
          if h_183463883633 : n ≤ 183463883633 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01238 n (by omega) (by omega)
          else
            if h_183923319473 : n ≤ 183923319473 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01239 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01240 n (by omega) (by omega)
        else
          if h_184845678161 : n ≤ 184845678161 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01241 n (by omega) (by omega)
          else
            if h_185308606823 : n ≤ 185308606823 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01242 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01243 n (by omega) (by omega)
      else
        if h_187172052959 : n ≤ 187172052959 then
          if h_186237977557 : n ≤ 186237977557 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01244 n (by omega) (by omega)
          else
            if h_186704425697 : n ≤ 186704425697 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01245 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01246 n (by omega) (by omega)
        else
          if h_188110856819 : n ≤ 188110856819 then
            if h_187640862301 : n ≤ 187640862301 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01247 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01248 n (by omega) (by omega)
          else
            if h_188582039609 : n ≤ 188582039609 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01249 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01250 n (by omega) (by omega)
