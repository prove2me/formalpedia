-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp046
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:08.846743+00:00
-- url     : https://prove2.me/submissions/6059d2c7-23bd-4f72-a4f6-4a64d70c9dac

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_4d.hex_65.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02251
import Theorems.hex_f0.hex_db.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02252
import Theorems.hex_38.hex_37.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02253
import Theorems.hex_16.hex_c3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02254
import Theorems.hex_95.hex_7e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02255
import Theorems.hex_73.hex_58.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02256
import Theorems.hex_2c.hex_83.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02257
import Theorems.hex_1a.hex_2d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02258
import Theorems.hex_30.hex_87.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02259
import Theorems.hex_ec.hex_4d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02260
import Theorems.hex_e3.hex_4b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02261
import Theorems.hex_f8.hex_62.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02262
import Theorems.hex_c1.hex_fb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02263
import Theorems.hex_22.hex_42.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02264
import Theorems.hex_0f.hex_fb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02265
import Theorems.hex_46.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02266
import Theorems.hex_65.hex_f4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02267
import Theorems.hex_4c.hex_59.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02268
import Theorems.hex_70.hex_13.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02269
import Theorems.hex_ee.hex_92.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02270
import Theorems.hex_72.hex_56.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02271
import Theorems.hex_b1.hex_28.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02272
import Theorems.hex_9a.hex_f1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02273
import Theorems.hex_d9.hex_6c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02274
import Theorems.hex_56.hex_dd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02275
import Theorems.hex_1d.hex_a4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02276
import Theorems.hex_e7.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02277
import Theorems.hex_ef.hex_b6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02278
import Theorems.hex_da.hex_b7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02279
import Theorems.hex_73.hex_b3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02280
import Theorems.hex_b6.hex_43.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02281
import Theorems.hex_5b.hex_7e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02282
import Theorems.hex_ed.hex_92.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02283
import Theorems.hex_a7.hex_de.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02284
import Theorems.hex_5c.hex_de.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02285
import Theorems.hex_e2.hex_dd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02286
import Theorems.hex_dd.hex_76.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02287
import Theorems.hex_e6.hex_4e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02288
import Theorems.hex_1b.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02289
import Theorems.hex_28.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02290
import Theorems.hex_2c.hex_7d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02291
import Theorems.hex_d7.hex_d1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02292
import Theorems.hex_06.hex_d7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02293
import Theorems.hex_93.hex_64.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02294
import Theorems.hex_62.hex_74.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02295
import Theorems.hex_b6.hex_2c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02296
import Theorems.hex_e2.hex_ce.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02297
import Theorems.hex_d0.hex_fe.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02298
import Theorems.hex_69.hex_8d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02299
import Theorems.hex_37.hex_f8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02300

theorem solution (n : Nat)
    (hn : 2363065123879 < n) (hupper : n <= 2681425988221) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_2517245092787 : n ≤ 2517245092787 then
    if h_2435862594443 : n ≤ 2435862594443 then
      if h_2399189279369 : n ≤ 2399189279369 then
        if h_2381059070653 : n ≤ 2381059070653 then
          if h_2369048029081 : n ≤ 2369048029081 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02251 n (by omega) (by omega)
          else
            if h_2375045998651 : n ≤ 2375045998651 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02252 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02253 n (by omega) (by omega)
        else
          if h_2387087282911 : n ≤ 2387087282911 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02254 n (by omega) (by omega)
          else
            if h_2393130673009 : n ≤ 2393130673009 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02255 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02256 n (by omega) (by omega)
      else
        if h_2417456776037 : n ≤ 2417456776037 then
          if h_2405263139831 : n ≤ 2405263139831 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02257 n (by omega) (by omega)
          else
            if h_2411352292589 : n ≤ 2411352292589 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02258 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02259 n (by omega) (by omega)
        else
          if h_2423576628541 : n ≤ 2423576628541 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02260 n (by omega) (by omega)
          else
            if h_2429711888491 : n ≤ 2429711888491 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02261 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02262 n (by omega) (by omega)
    else
      if h_2473093370479 : n ≤ 2473093370479 then
        if h_2454407776127 : n ≤ 2454407776127 then
          if h_2442028785151 : n ≤ 2442028785151 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02263 n (by omega) (by omega)
          else
            if h_2448210499451 : n ≤ 2448210499451 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02264 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02265 n (by omega) (by omega)
        else
          if h_2460620654137 : n ≤ 2460620654137 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02266 n (by omega) (by omega)
          else
            if h_2466849172523 : n ≤ 2466849172523 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02267 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02268 n (by omega) (by omega)
      else
        if h_2491920434519 : n ≤ 2491920434519 then
          if h_2479353287227 : n ≤ 2479353287227 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02269 n (by omega) (by omega)
          else
            if h_2485628962129 : n ≤ 2485628962129 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02270 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02271 n (by omega) (by omega)
        else
          if h_2504550930533 : n ≤ 2504550930533 then
            if h_2498227744169 : n ≤ 2498227744169 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02272 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02273 n (by omega) (by omega)
          else
            if h_2510890033453 : n ≤ 2510890033453 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02274 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02275 n (by omega) (by omega)
  else
    if h_2594765039567 : n ≤ 2594765039567 then
      if h_2555712776137 : n ≤ 2555712776137 then
        if h_2536406408857 : n ≤ 2536406408857 then
          if h_2523616148411 : n ≤ 2523616148411 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02276 n (by omega) (by omega)
          else
            if h_2530003240393 : n ≤ 2530003240393 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02277 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02278 n (by omega) (by omega)
        else
          if h_2542825694093 : n ≤ 2542825694093 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02279 n (by omega) (by omega)
          else
            if h_2549261136379 : n ≤ 2549261136379 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02280 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02281 n (by omega) (by omega)
      else
        if h_2575165286299 : n ≤ 2575165286299 then
          if h_2562180653863 : n ≤ 2562180653863 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02282 n (by omega) (by omega)
          else
            if h_2568664810351 : n ≤ 2568664810351 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02283 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02284 n (by omega) (by omega)
        else
          if h_2581682122223 : n ≤ 2581682122223 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02285 n (by omega) (by omega)
          else
            if h_2588215359749 : n ≤ 2588215359749 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02286 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02287 n (by omega) (by omega)
    else
      if h_2634410717651 : n ≤ 2634410717651 then
        if h_2614513144597 : n ≤ 2614513144597 then
          if h_2601331202801 : n ≤ 2601331202801 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02288 n (by omega) (by omega)
          else
            if h_2607913890737 : n ≤ 2607913890737 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02289 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02290 n (by omega) (by omega)
        else
          if h_2621129006071 : n ≤ 2621129006071 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02291 n (by omega) (by omega)
          else
            if h_2627761516607 : n ≤ 2627761516607 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02292 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02293 n (by omega) (by omega)
      else
        if h_2654458883897 : n ≤ 2654458883897 then
          if h_2641076651399 : n ≤ 2641076651399 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02294 n (by omega) (by omega)
          else
            if h_2647759359521 : n ≤ 2647759359521 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02295 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02296 n (by omega) (by omega)
        else
          if h_2667908550217 : n ≤ 2667908550217 then
            if h_2661175266773 : n ≤ 2661175266773 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02297 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02298 n (by omega) (by omega)
          else
            if h_2674658776541 : n ≤ 2674658776541 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02299 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02300 n (by omega) (by omega)
