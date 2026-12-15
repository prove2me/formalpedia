-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp011
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:47.153312+00:00
-- url     : https://prove2.me/submissions/fc4c6c6f-2cb9-4bc3-ab57-05510e8c1154

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_0c.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00501
import Theorems.hex_8e.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00502
import Theorems.hex_0d.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00503
import Theorems.hex_6d.hex_a5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00504
import Theorems.hex_9b.hex_d5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00505
import Theorems.hex_53.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00506
import Theorems.hex_be.hex_f2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00507
import Theorems.hex_40.hex_59.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00508
import Theorems.hex_05.hex_f3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00509
import Theorems.hex_35.hex_e7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00510
import Theorems.hex_d9.hex_f5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00511
import Theorems.hex_46.hex_ff.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00512
import Theorems.hex_4a.hex_96.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00513
import Theorems.hex_55.hex_b3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00514
import Theorems.hex_4c.hex_79.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00515
import Theorems.hex_8e.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00516
import Theorems.hex_f3.hex_81.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00517
import Theorems.hex_6e.hex_80.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00518
import Theorems.hex_2d.hex_fd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00519
import Theorems.hex_b6.hex_2d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00520
import Theorems.hex_71.hex_eb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00521
import Theorems.hex_8c.hex_f5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00522
import Theorems.hex_8a.hex_6f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00523
import Theorems.hex_f5.hex_79.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00524
import Theorems.hex_d8.hex_af.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00525
import Theorems.hex_f7.hex_cb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00526
import Theorems.hex_cf.hex_86.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00527
import Theorems.hex_d4.hex_96.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00528
import Theorems.hex_8f.hex_ec.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00529
import Theorems.hex_d6.hex_2e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00530
import Theorems.hex_e0.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00531
import Theorems.hex_50.hex_73.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00532
import Theorems.hex_67.hex_00.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00533
import Theorems.hex_9b.hex_df.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00534
import Theorems.hex_3b.hex_53.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00535
import Theorems.hex_9c.hex_63.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00536
import Theorems.hex_26.hex_45.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00537
import Theorems.hex_70.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00538
import Theorems.hex_ad.hex_41.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00539
import Theorems.hex_16.hex_d0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00540
import Theorems.hex_71.hex_1c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00541
import Theorems.hex_46.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00542
import Theorems.hex_d4.hex_71.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00543
import Theorems.hex_b9.hex_74.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00544
import Theorems.hex_c8.hex_0d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00545
import Theorems.hex_0d.hex_8c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00546
import Theorems.hex_63.hex_cb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00547
import Theorems.hex_1d.hex_9a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00548
import Theorems.hex_13.hex_69.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00549
import Theorems.hex_bb.hex_61.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00550

theorem solution (n : Nat)
    (hn : 32276278889 < n) (hupper : n <= 36137549639) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_34151144473 : n ≤ 34151144473 then
    if h_33162707351 : n ≤ 33162707351 then
      if h_32716422679 : n ≤ 32716422679 then
        if h_32495588569 : n ≤ 32495588569 then
          if h_32349213373 : n ≤ 32349213373 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00501 n (by omega) (by omega)
          else
            if h_32422316483 : n ≤ 32422316483 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00502 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00503 n (by omega) (by omega)
        else
          if h_32569030051 : n ≤ 32569030051 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00504 n (by omega) (by omega)
          else
            if h_32642641277 : n ≤ 32642641277 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00505 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00506 n (by omega) (by omega)
      else
        if h_32938791971 : n ≤ 32938791971 then
          if h_32790374581 : n ≤ 32790374581 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00507 n (by omega) (by omega)
          else
            if h_32864497579 : n ≤ 32864497579 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00508 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00509 n (by omega) (by omega)
        else
          if h_33013258039 : n ≤ 33013258039 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00510 n (by omega) (by omega)
          else
            if h_33087896371 : n ≤ 33087896371 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00511 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00512 n (by omega) (by omega)
    else
      if h_33615220937 : n ≤ 33615220937 then
        if h_33388180087 : n ≤ 33388180087 then
          if h_33237691373 : n ≤ 33237691373 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00513 n (by omega) (by omega)
          else
            if h_33312848791 : n ≤ 33312848791 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00514 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00515 n (by omega) (by omega)
        else
          if h_33463685611 : n ≤ 33463685611 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00516 n (by omega) (by omega)
          else
            if h_33539365787 : n ≤ 33539365787 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00517 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00518 n (by omega) (by omega)
      else
        if h_33843841159 : n ≤ 33843841159 then
          if h_33691251623 : n ≤ 33691251623 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00519 n (by omega) (by omega)
          else
            if h_33767458199 : n ≤ 33767458199 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00520 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00521 n (by omega) (by omega)
        else
          if h_33997137709 : n ≤ 33997137709 then
            if h_33920400859 : n ≤ 33920400859 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00522 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00523 n (by omega) (by omega)
          else
            if h_34074052123 : n ≤ 34074052123 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00524 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00525 n (by omega) (by omega)
  else
    if h_35090290531 : n ≤ 35090290531 then
      if h_34617460271 : n ≤ 34617460271 then
        if h_34383493777 : n ≤ 34383493777 then
          if h_34228415269 : n ≤ 34228415269 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00526 n (by omega) (by omega)
          else
            if h_34305864917 : n ≤ 34305864917 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00527 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00528 n (by omega) (by omega)
        else
          if h_34461302357 : n ≤ 34461302357 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00529 n (by omega) (by omega)
          else
            if h_34539291047 : n ≤ 34539291047 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00530 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00531 n (by omega) (by omega)
      else
        if h_34853055287 : n ≤ 34853055287 then
          if h_34695810379 : n ≤ 34695810379 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00532 n (by omega) (by omega)
          else
            if h_34774341947 : n ≤ 34774341947 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00533 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00534 n (by omega) (by omega)
        else
          if h_34931950883 : n ≤ 34931950883 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00535 n (by omega) (by omega)
          else
            if h_35011029149 : n ≤ 35011029149 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00536 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00537 n (by omega) (by omega)
    else
      if h_35569728329 : n ≤ 35569728329 then
        if h_35329177523 : n ≤ 35329177523 then
          if h_35169735479 : n ≤ 35169735479 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00538 n (by omega) (by omega)
          else
            if h_35249364197 : n ≤ 35249364197 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00539 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00540 n (by omega) (by omega)
        else
          if h_35409175693 : n ≤ 35409175693 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00541 n (by omega) (by omega)
          else
            if h_35489359163 : n ≤ 35489359163 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00542 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00543 n (by omega) (by omega)
      else
        if h_35811954499 : n ≤ 35811954499 then
          if h_35650283611 : n ≤ 35650283611 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00544 n (by omega) (by omega)
          else
            if h_35731025531 : n ≤ 35731025531 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00545 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00546 n (by omega) (by omega)
        else
          if h_35974375357 : n ≤ 35974375357 then
            if h_35893070957 : n ≤ 35893070957 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00547 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00548 n (by omega) (by omega)
          else
            if h_36055868119 : n ≤ 36055868119 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00549 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00550 n (by omega) (by omega)
