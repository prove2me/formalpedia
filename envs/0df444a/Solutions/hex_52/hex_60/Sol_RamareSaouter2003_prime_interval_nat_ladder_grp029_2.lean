-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp029
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:25.833513+00:00
-- url     : https://prove2.me/submissions/ae95004a-aff8-435e-bb52-6b9bcaf9cfd3

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_55.hex_47.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01401
import Theorems.hex_65.hex_aa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01402
import Theorems.hex_8f.hex_5c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01403
import Theorems.hex_07.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01404
import Theorems.hex_44.hex_a5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01405
import Theorems.hex_c8.hex_cb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01406
import Theorems.hex_7e.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01407
import Theorems.hex_cb.hex_9e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01408
import Theorems.hex_8a.hex_68.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01409
import Theorems.hex_2f.hex_66.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01410
import Theorems.hex_fd.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01411
import Theorems.hex_e2.hex_7d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01412
import Theorems.hex_81.hex_56.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01413
import Theorems.hex_1e.hex_c6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01414
import Theorems.hex_9d.hex_ce.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01415
import Theorems.hex_fe.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01416
import Theorems.hex_99.hex_ec.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01417
import Theorems.hex_18.hex_1e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01418
import Theorems.hex_07.hex_19.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01419
import Theorems.hex_11.hex_a1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01420
import Theorems.hex_fa.hex_ab.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01421
import Theorems.hex_58.hex_83.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01422
import Theorems.hex_bc.hex_d9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01423
import Theorems.hex_3f.hex_b0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01424
import Theorems.hex_52.hex_3b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01425
import Theorems.hex_67.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01426
import Theorems.hex_34.hex_c4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01427
import Theorems.hex_bd.hex_d8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01428
import Theorems.hex_d3.hex_1e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01429
import Theorems.hex_79.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01430
import Theorems.hex_4d.hex_4c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01431
import Theorems.hex_a0.hex_ed.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01432
import Theorems.hex_a2.hex_7d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01433
import Theorems.hex_dd.hex_19.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01434
import Theorems.hex_43.hex_3d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01435
import Theorems.hex_00.hex_65.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01436
import Theorems.hex_94.hex_7d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01437
import Theorems.hex_bd.hex_5d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01438
import Theorems.hex_23.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01439
import Theorems.hex_4f.hex_11.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01440
import Theorems.hex_ef.hex_11.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01441
import Theorems.hex_94.hex_4d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01442
import Theorems.hex_d6.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01443
import Theorems.hex_87.hex_66.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01444
import Theorems.hex_6a.hex_6a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01445
import Theorems.hex_c5.hex_76.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01446
import Theorems.hex_ba.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01447
import Theorems.hex_3e.hex_09.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01448
import Theorems.hex_98.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01449
import Theorems.hex_ea.hex_82.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01450

theorem solution (n : Nat)
    (hn : 275326001903 < n) (hupper : n <= 312172099721) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_293165409577 : n ≤ 293165409577 then
    if h_283747921229 : n ≤ 283747921229 then
      if h_279504948823 : n ≤ 279504948823 then
        if h_277407533453 : n ≤ 277407533453 then
          if h_276018088417 : n ≤ 276018088417 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01401 n (by omega) (by omega)
          else
            if h_276711930769 : n ≤ 276711930769 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01402 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01403 n (by omega) (by omega)
        else
          if h_278104901033 : n ≤ 278104901033 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01404 n (by omega) (by omega)
          else
            if h_278804037997 : n ≤ 278804037997 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01405 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01406 n (by omega) (by omega)
      else
        if h_281618370277 : n ≤ 281618370277 then
          if h_280207638103 : n ≤ 280207638103 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01407 n (by omega) (by omega)
          else
            if h_280912110377 : n ≤ 280912110377 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01408 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01409 n (by omega) (by omega)
        else
          if h_282326422321 : n ≤ 282326422321 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01410 n (by omega) (by omega)
          else
            if h_283036271101 : n ≤ 283036271101 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01411 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01412 n (by omega) (by omega)
    else
      if h_288055909153 : n ≤ 288055909153 then
        if h_285893725787 : n ≤ 285893725787 then
          if h_284461377289 : n ≤ 284461377289 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01413 n (by omega) (by omega)
          else
            if h_285176643929 : n ≤ 285176643929 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01414 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01415 n (by omega) (by omega)
        else
          if h_286612627481 : n ≤ 286612627481 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01416 n (by omega) (by omega)
          else
            if h_287333353721 : n ≤ 287333353721 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01417 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01418 n (by omega) (by omega)
      else
        if h_290234597491 : n ≤ 290234597491 then
          if h_288780298459 : n ≤ 288780298459 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01419 n (by omega) (by omega)
          else
            if h_289506526321 : n ≤ 289506526321 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01420 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01421 n (by omega) (by omega)
        else
          if h_291696288547 : n ≤ 291696288547 then
            if h_290964516671 : n ≤ 290964516671 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01422 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01423 n (by omega) (by omega)
          else
            if h_292429917937 : n ≤ 292429917937 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01424 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01425 n (by omega) (by omega)
  else
    if h_302138312323 : n ≤ 302138312323 then
      if h_297617734331 : n ≤ 297617734331 then
        if h_295383105653 : n ≤ 295383105653 then
          if h_293902768219 : n ≤ 293902768219 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01426 n (by omega) (by omega)
          else
            if h_294641998627 : n ≤ 294641998627 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01427 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01428 n (by omega) (by omega)
        else
          if h_296126093993 : n ≤ 296126093993 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01429 n (by omega) (by omega)
          else
            if h_296870968631 : n ≤ 296870968631 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01430 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01431 n (by omega) (by omega)
      else
        if h_299869426099 : n ≤ 299869426099 then
          if h_298366395913 : n ≤ 298366395913 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01432 n (by omega) (by omega)
          else
            if h_299116958221 : n ≤ 299116958221 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01433 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01434 n (by omega) (by omega)
        else
          if h_300623804357 : n ≤ 300623804357 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01435 n (by omega) (by omega)
          else
            if h_301380098177 : n ≤ 301380098177 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01436 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01437 n (by omega) (by omega)
    else
      if h_306728200087 : n ≤ 306728200087 then
        if h_304424525851 : n ≤ 304424525851 then
          if h_302898451703 : n ≤ 302898451703 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01438 n (by omega) (by omega)
          else
            if h_303660521261 : n ≤ 303660521261 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01439 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01440 n (by omega) (by omega)
        else
          if h_305190470573 : n ≤ 305190470573 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01441 n (by omega) (by omega)
          else
            if h_305958360307 : n ≤ 305958360307 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01442 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01443 n (by omega) (by omega)
      else
        if h_309049469123 : n ≤ 309049469123 then
          if h_307499994671 : n ≤ 307499994671 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01444 n (by omega) (by omega)
          else
            if h_308273749451 : n ≤ 308273749451 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01445 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01446 n (by omega) (by omega)
        else
          if h_310606824043 : n ≤ 310606824043 then
            if h_309827159063 : n ≤ 309827159063 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01447 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01448 n (by omega) (by omega)
          else
            if h_311388469193 : n ≤ 311388469193 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01449 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01450 n (by omega) (by omega)
