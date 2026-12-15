-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp084
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:13:32.255877+00:00
-- url     : https://prove2.me/submissions/ef6b8493-545c-4eec-8638-7f5fa1f0075a

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_9e.hex_0f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04151
import Theorems.hex_fa.hex_e1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04152
import Theorems.hex_8e.hex_bc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04153
import Theorems.hex_c9.hex_3e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04154
import Theorems.hex_43.hex_50.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04155
import Theorems.hex_64.hex_58.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04156
import Theorems.hex_06.hex_6a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04157
import Theorems.hex_0c.hex_fc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04158
import Theorems.hex_69.hex_62.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04159
import Theorems.hex_98.hex_65.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04160
import Theorems.hex_88.hex_4a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04161
import Theorems.hex_d8.hex_00.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04162
import Theorems.hex_fb.hex_c9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04163
import Theorems.hex_7d.hex_4a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04164
import Theorems.hex_d6.hex_26.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04165
import Theorems.hex_30.hex_39.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04166
import Theorems.hex_6c.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04167
import Theorems.hex_53.hex_6c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04168
import Theorems.hex_a6.hex_a2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04169
import Theorems.hex_7d.hex_a6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04170
import Theorems.hex_f5.hex_90.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04171
import Theorems.hex_5e.hex_ba.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04172
import Theorems.hex_ee.hex_0e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04173
import Theorems.hex_ea.hex_f0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04174
import Theorems.hex_39.hex_e3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04175
import Theorems.hex_b7.hex_d7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04176
import Theorems.hex_58.hex_d2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04177
import Theorems.hex_f7.hex_a9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04178
import Theorems.hex_c8.hex_94.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04179
import Theorems.hex_b7.hex_64.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04180
import Theorems.hex_11.hex_24.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04181
import Theorems.hex_9e.hex_8e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04182
import Theorems.hex_71.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04183
import Theorems.hex_93.hex_e5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04184
import Theorems.hex_cf.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04185
import Theorems.hex_58.hex_fe.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04186
import Theorems.hex_67.hex_2e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04187
import Theorems.hex_13.hex_15.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04188
import Theorems.hex_4d.hex_c3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04189
import Theorems.hex_8b.hex_b1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04190
import Theorems.hex_fb.hex_4d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04191
import Theorems.hex_c0.hex_de.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04192
import Theorems.hex_01.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04193
import Theorems.hex_ec.hex_8d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04194
import Theorems.hex_29.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04195
import Theorems.hex_61.hex_b5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04196
import Theorems.hex_62.hex_95.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04197
import Theorems.hex_23.hex_ac.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04198
import Theorems.hex_03.hex_d5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04199
import Theorems.hex_5d.hex_94.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04200

theorem solution (n : Nat)
    (hn : 281681085386551 < n) (hupper : n <= 324415616742421) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_302296547621899 : n ≤ 302296547621899 then
    if h_291395972951173 : n ≤ 291395972951173 then
      if h_286498154754191 : n ≤ 286498154754191 then
        if h_284079306463319 : n ≤ 284079306463319 then
          if h_282478085781011 : n ≤ 282478085781011 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04151 n (by omega) (by omega)
          else
            if h_283277390021671 : n ≤ 283277390021671 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04152 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04153 n (by omega) (by omega)
        else
          if h_284883234882923 : n ≤ 284883234882923 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04154 n (by omega) (by omega)
          else
            if h_285689718790339 : n ≤ 285689718790339 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04155 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04156 n (by omega) (by omega)
      else
        if h_288935518279619 : n ≤ 288935518279619 then
          if h_287309157304441 : n ≤ 287309157304441 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04157 n (by omega) (by omega)
          else
            if h_288119878263331 : n ≤ 288119878263331 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04158 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04159 n (by omega) (by omega)
        else
          if h_289753398698033 : n ≤ 289753398698033 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04160 n (by omega) (by omega)
          else
            if h_290573729948609 : n ≤ 290573729948609 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04161 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04162 n (by omega) (by omega)
    else
      if h_296377273298321 : n ≤ 296377273298321 then
        if h_293876082686917 : n ≤ 293876082686917 then
          if h_292220951045623 : n ≤ 292220951045623 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04163 n (by omega) (by omega)
          else
            if h_293047812854123 : n ≤ 293047812854123 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04164 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04165 n (by omega) (by omega)
        else
          if h_294707823056893 : n ≤ 294707823056893 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04166 n (by omega) (by omega)
          else
            if h_295541803547981 : n ≤ 295541803547981 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04167 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04168 n (by omega) (by omega)
      else
        if h_298899781592129 : n ≤ 298899781592129 then
          if h_297214645714717 : n ≤ 297214645714717 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04169 n (by omega) (by omega)
          else
            if h_298056031676497 : n ≤ 298056031676497 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04170 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04171 n (by omega) (by omega)
        else
          if h_300593980123747 : n ≤ 300593980123747 then
            if h_299745832366831 : n ≤ 299745832366831 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04172 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04173 n (by omega) (by omega)
          else
            if h_301444645056827 : n ≤ 301444645056827 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04174 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04175 n (by omega) (by omega)
  else
    if h_312717535159273 : n ≤ 312717535159273 then
      if h_307462873752257 : n ≤ 307462873752257 then
        if h_304869838788149 : n ≤ 304869838788149 then
          if h_303152403527639 : n ≤ 303152403527639 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04176 n (by omega) (by omega)
          else
            if h_304010270875217 : n ≤ 304010270875217 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04177 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04178 n (by omega) (by omega)
        else
          if h_305732894420293 : n ≤ 305732894420293 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04179 n (by omega) (by omega)
          else
            if h_306595521703643 : n ≤ 306595521703643 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04180 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04181 n (by omega) (by omega)
      else
        if h_310078510247591 : n ≤ 310078510247591 then
          if h_308332853771027 : n ≤ 308332853771027 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04182 n (by omega) (by omega)
          else
            if h_309205189220891 : n ≤ 309205189220891 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04183 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04184 n (by omega) (by omega)
        else
          if h_310955320655377 : n ≤ 310955320655377 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04185 n (by omega) (by omega)
          else
            if h_311834851872931 : n ≤ 311834851872931 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04186 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04187 n (by omega) (by omega)
    else
      if h_318064976405611 : n ≤ 318064976405611 then
        if h_315379675213919 : n ≤ 315379675213919 then
          if h_313602456503131 : n ≤ 313602456503131 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04188 n (by omega) (by omega)
          else
            if h_314489835684523 : n ≤ 314489835684523 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04189 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04190 n (by omega) (by omega)
        else
          if h_316271625628019 : n ≤ 316271625628019 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04191 n (by omega) (by omega)
          else
            if h_317167079029967 : n ≤ 317167079029967 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04192 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04193 n (by omega) (by omega)
      else
        if h_320770615405327 : n ≤ 320770615405327 then
          if h_318965214349979 : n ≤ 318965214349979 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04194 n (by omega) (by omega)
          else
            if h_319867080716459 : n ≤ 319867080716459 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04195 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04196 n (by omega) (by omega)
        else
          if h_322587759120629 : n ≤ 322587759120629 then
            if h_321677539637947 : n ≤ 321677539637947 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04197 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04198 n (by omega) (by omega)
          else
            if h_323501024574443 : n ≤ 323501024574443 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04199 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04200 n (by omega) (by omega)
