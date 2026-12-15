-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp027
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:26.195628+00:00
-- url     : https://prove2.me/submissions/250a1d7a-faed-4ccb-9382-bcb0380007cd

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_f2.hex_a6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01301
import Theorems.hex_88.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01302
import Theorems.hex_ee.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01303
import Theorems.hex_6d.hex_74.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01304
import Theorems.hex_7b.hex_0a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01305
import Theorems.hex_c8.hex_42.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01306
import Theorems.hex_e4.hex_0b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01307
import Theorems.hex_84.hex_f4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01308
import Theorems.hex_a2.hex_32.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01309
import Theorems.hex_99.hex_b3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01310
import Theorems.hex_45.hex_9a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01311
import Theorems.hex_d1.hex_01.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01312
import Theorems.hex_f1.hex_99.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01313
import Theorems.hex_1f.hex_48.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01314
import Theorems.hex_fb.hex_55.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01315
import Theorems.hex_77.hex_92.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01316
import Theorems.hex_fc.hex_c4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01317
import Theorems.hex_d4.hex_05.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01318
import Theorems.hex_19.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01319
import Theorems.hex_3b.hex_b6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01320
import Theorems.hex_f6.hex_10.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01321
import Theorems.hex_bf.hex_28.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01322
import Theorems.hex_2f.hex_a9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01323
import Theorems.hex_44.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01324
import Theorems.hex_ec.hex_54.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01325
import Theorems.hex_12.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01326
import Theorems.hex_71.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01327
import Theorems.hex_c2.hex_6b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01328
import Theorems.hex_51.hex_a1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01329
import Theorems.hex_39.hex_c4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01330
import Theorems.hex_8d.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01331
import Theorems.hex_45.hex_1b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01332
import Theorems.hex_db.hex_5d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01333
import Theorems.hex_81.hex_4c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01334
import Theorems.hex_49.hex_9f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01335
import Theorems.hex_21.hex_c9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01336
import Theorems.hex_30.hex_79.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01337
import Theorems.hex_d9.hex_3a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01338
import Theorems.hex_f1.hex_fd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01339
import Theorems.hex_08.hex_9f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01340
import Theorems.hex_cc.hex_a6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01341
import Theorems.hex_4d.hex_42.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01342
import Theorems.hex_1a.hex_d6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01343
import Theorems.hex_9b.hex_e2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01344
import Theorems.hex_d3.hex_8a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01345
import Theorems.hex_ed.hex_11.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01346
import Theorems.hex_de.hex_68.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01347
import Theorems.hex_c1.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01348
import Theorems.hex_28.hex_46.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01349
import Theorems.hex_38.hex_cf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01350

theorem solution (n : Nat)
    (hn : 214261267621 < n) (hupper : n <= 242864356649) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_228110781911 : n ≤ 228110781911 then
    if h_220799824691 : n ≤ 220799824691 then
      if h_217505749693 : n ≤ 217505749693 then
        if h_215877356857 : n ≤ 215877356857 then
          if h_214798602769 : n ≤ 214798602769 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01301 n (by omega) (by omega)
          else
            if h_215337298039 : n ≤ 215337298039 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01302 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01303 n (by omega) (by omega)
        else
          if h_216418782751 : n ≤ 216418782751 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01304 n (by omega) (by omega)
          else
            if h_216961579183 : n ≤ 216961579183 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01305 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01306 n (by omega) (by omega)
      else
        if h_219146540527 : n ≤ 219146540527 then
          if h_218051297707 : n ≤ 218051297707 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01307 n (by omega) (by omega)
          else
            if h_218598226837 : n ≤ 218598226837 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01308 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01309 n (by omega) (by omega)
        else
          if h_219696242407 : n ≤ 219696242407 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01310 n (by omega) (by omega)
          else
            if h_220247335927 : n ≤ 220247335927 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01311 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01312 n (by omega) (by omega)
    else
      if h_224144258209 : n ≤ 224144258209 then
        if h_222465698461 : n ≤ 222465698461 then
          if h_221353712369 : n ≤ 221353712369 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01313 n (by omega) (by omega)
          else
            if h_221909002417 : n ≤ 221909002417 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01314 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01315 n (by omega) (by omega)
        else
          if h_223023804067 : n ≤ 223023804067 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01316 n (by omega) (by omega)
          else
            if h_223583322659 : n ≤ 223583322659 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01317 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01318 n (by omega) (by omega)
      else
        if h_225835601729 : n ≤ 225835601729 then
          if h_224706614129 : n ≤ 224706614129 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01319 n (by omega) (by omega)
          else
            if h_225270394093 : n ≤ 225270394093 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01320 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01321 n (by omega) (by omega)
        else
          if h_226970314553 : n ≤ 226970314553 then
            if h_226402240681 : n ≤ 226402240681 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01322 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01323 n (by omega) (by omega)
          else
            if h_227539827029 : n ≤ 227539827029 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01324 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01325 n (by omega) (by omega)
  else
    if h_235076091997 : n ≤ 235076091997 then
      if h_231567006641 : n ≤ 231567006641 then
        if h_229832337167 : n ≤ 229832337167 then
          if h_228683182709 : n ≤ 228683182709 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01326 n (by omega) (by omega)
          else
            if h_229257033211 : n ≤ 229257033211 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01327 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01328 n (by omega) (by omega)
        else
          if h_230409098243 : n ≤ 230409098243 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01329 n (by omega) (by omega)
          else
            if h_230987320171 : n ≤ 230987320171 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01330 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01331 n (by omega) (by omega)
      else
        if h_233314891009 : n ≤ 233314891009 then
          if h_232148161409 : n ≤ 232148161409 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01332 n (by omega) (by omega)
          else
            if h_232730788271 : n ≤ 232730788271 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01333 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01334 n (by omega) (by omega)
        else
          if h_233900473361 : n ≤ 233900473361 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01335 n (by omega) (by omega)
          else
            if h_234487539079 : n ≤ 234487539079 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01336 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01337 n (by omega) (by omega)
    else
      if h_238638853909 : n ≤ 238638853909 then
        if h_236850711931 : n ≤ 236850711931 then
          if h_235666135889 : n ≤ 235666135889 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01338 n (by omega) (by omega)
          else
            if h_236257674599 : n ≤ 236257674599 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01339 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01340 n (by omega) (by omega)
        else
          if h_237445251661 : n ≤ 237445251661 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01341 n (by omega) (by omega)
          else
            if h_238041297727 : n ≤ 238041297727 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01342 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01343 n (by omega) (by omega)
      else
        if h_240440621969 : n ≤ 240440621969 then
          if h_239237924089 : n ≤ 239237924089 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01344 n (by omega) (by omega)
          else
            if h_239838512161 : n ≤ 239838512161 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01345 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01346 n (by omega) (by omega)
        else
          if h_241649422327 : n ≤ 241649422327 then
            if h_241044257413 : n ≤ 241044257413 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01347 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01348 n (by omega) (by omega)
          else
            if h_242256120811 : n ≤ 242256120811 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01349 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01350 n (by omega) (by omega)
