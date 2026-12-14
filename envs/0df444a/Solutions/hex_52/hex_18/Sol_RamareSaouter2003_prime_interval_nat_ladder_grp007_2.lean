-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp007
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:08:11.22636+00:00
-- url     : https://prove2.me/submissions/59a641ab-8041-4b21-82f5-256eb489739e

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_30.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00301
import Theorems.hex_5a.hex_dc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00302
import Theorems.hex_0d.hex_b9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00303
import Theorems.hex_82.hex_dd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00304
import Theorems.hex_64.hex_8b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00305
import Theorems.hex_d2.hex_03.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00306
import Theorems.hex_89.hex_22.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00307
import Theorems.hex_66.hex_f0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00308
import Theorems.hex_61.hex_37.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00309
import Theorems.hex_86.hex_10.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00310
import Theorems.hex_6f.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00311
import Theorems.hex_ab.hex_07.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00312
import Theorems.hex_71.hex_90.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00313
import Theorems.hex_f6.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00314
import Theorems.hex_46.hex_84.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00315
import Theorems.hex_60.hex_eb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00316
import Theorems.hex_6b.hex_f8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00317
import Theorems.hex_fd.hex_54.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00318
import Theorems.hex_28.hex_c4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00319
import Theorems.hex_fe.hex_5c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00320
import Theorems.hex_a0.hex_c7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00321
import Theorems.hex_f6.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00322
import Theorems.hex_33.hex_25.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00323
import Theorems.hex_8b.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00324
import Theorems.hex_56.hex_c6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00325
import Theorems.hex_b8.hex_04.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00326
import Theorems.hex_d7.hex_ff.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00327
import Theorems.hex_e5.hex_1e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00328
import Theorems.hex_29.hex_28.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00329
import Theorems.hex_5d.hex_87.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00330
import Theorems.hex_88.hex_e5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00331
import Theorems.hex_e6.hex_55.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00332
import Theorems.hex_57.hex_94.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00333
import Theorems.hex_ef.hex_8b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00334
import Theorems.hex_d4.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00335
import Theorems.hex_6d.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00336
import Theorems.hex_5b.hex_95.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00337
import Theorems.hex_56.hex_a9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00338
import Theorems.hex_9d.hex_7e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00339
import Theorems.hex_db.hex_77.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00340
import Theorems.hex_c5.hex_d4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00341
import Theorems.hex_e0.hex_60.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00342
import Theorems.hex_31.hex_eb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00343
import Theorems.hex_31.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00344
import Theorems.hex_31.hex_0a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00345
import Theorems.hex_9b.hex_8a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00346
import Theorems.hex_05.hex_f2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00347
import Theorems.hex_7d.hex_54.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00348
import Theorems.hex_8f.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00349
import Theorems.hex_18.hex_f4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00350

theorem solution (n : Nat)
    (hn : 20638678393 < n) (hupper : n <= 23060765993) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_21814640767 : n ≤ 21814640767 then
    if h_21194649461 : n ≤ 21194649461 then
      if h_20914734251 : n ≤ 20914734251 then
        if h_20776227361 : n ≤ 20776227361 then
          if h_20684422081 : n ≤ 20684422081 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00301 n (by omega) (by omega)
          else
            if h_20730271589 : n ≤ 20730271589 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00302 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00303 n (by omega) (by omega)
        else
          if h_20822289517 : n ≤ 20822289517 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00304 n (by omega) (by omega)
          else
            if h_20868458411 : n ≤ 20868458411 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00305 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00306 n (by omega) (by omega)
      else
        if h_21054205981 : n ≤ 21054205981 then
          if h_20961117277 : n ≤ 20961117277 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00307 n (by omega) (by omega)
          else
            if h_21007607767 : n ≤ 21007607767 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00308 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00309 n (by omega) (by omega)
        else
          if h_21100912171 : n ≤ 21100912171 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00310 n (by omega) (by omega)
          else
            if h_21147726583 : n ≤ 21147726583 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00311 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00312 n (by omega) (by omega)
    else
      if h_21478480081 : n ≤ 21478480081 then
        if h_21336071807 : n ≤ 21336071807 then
          if h_21241681159 : n ≤ 21241681159 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00313 n (by omega) (by omega)
          else
            if h_21288821861 : n ≤ 21288821861 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00314 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00315 n (by omega) (by omega)
        else
          if h_21383431339 : n ≤ 21383431339 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00316 n (by omega) (by omega)
          else
            if h_21430900727 : n ≤ 21430900727 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00317 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00318 n (by omega) (by omega)
      else
        if h_21621881557 : n ≤ 21621881557 then
          if h_21526169881 : n ≤ 21526169881 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00319 n (by omega) (by omega)
          else
            if h_21573970273 : n ≤ 21573970273 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00320 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00321 n (by omega) (by omega)
        else
          if h_21718037867 : n ≤ 21718037867 then
            if h_21669904013 : n ≤ 21669904013 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00322 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00323 n (by omega) (by omega)
          else
            if h_21766283347 : n ≤ 21766283347 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00324 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00325 n (by omega) (by omega)
  else
    if h_22403762077 : n ≤ 22403762077 then
      if h_22107151823 : n ≤ 22107151823 then
        if h_21960387643 : n ≤ 21960387643 then
          if h_21863110501 : n ≤ 21863110501 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00326 n (by omega) (by omega)
          else
            if h_21911692711 : n ≤ 21911692711 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00327 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00328 n (by omega) (by omega)
        else
          if h_22009195669 : n ≤ 22009195669 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00329 n (by omega) (by omega)
          else
            if h_22058116933 : n ≤ 22058116933 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00330 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00331 n (by omega) (by omega)
      else
        if h_22254940823 : n ≤ 22254940823 then
          if h_22156300609 : n ≤ 22156300609 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00332 n (by omega) (by omega)
          else
            if h_22205563481 : n ≤ 22205563481 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00333 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00334 n (by omega) (by omega)
        else
          if h_22304432831 : n ≤ 22304432831 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00335 n (by omega) (by omega)
          else
            if h_22354039817 : n ≤ 22354039817 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00336 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00337 n (by omega) (by omega)
    else
      if h_22704531281 : n ≤ 22704531281 then
        if h_22553623033 : n ≤ 22553623033 then
          if h_22453599841 : n ≤ 22453599841 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00338 n (by omega) (by omega)
          else
            if h_22503553409 : n ≤ 22503553409 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00339 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00340 n (by omega) (by omega)
        else
          if h_22603809049 : n ≤ 22603809049 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00341 n (by omega) (by omega)
          else
            if h_22654111691 : n ≤ 22654111691 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00342 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00343 n (by omega) (by omega)
      else
        if h_22856494303 : n ≤ 22856494303 then
          if h_22755068087 : n ≤ 22755068087 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00344 n (by omega) (by omega)
          else
            if h_22805722339 : n ≤ 22805722339 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00345 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00346 n (by omega) (by omega)
        else
          if h_22958392871 : n ≤ 22958392871 then
            if h_22907384449 : n ≤ 22907384449 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00347 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00348 n (by omega) (by omega)
          else
            if h_23009520007 : n ≤ 23009520007 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00349 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00350 n (by omega) (by omega)
