-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp052
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:08.326104+00:00
-- url     : https://prove2.me/submissions/4000ca7c-478b-4dc9-9c3d-5f7e83caae06

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_b0.hex_7e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02551
import Theorems.hex_c4.hex_27.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02552
import Theorems.hex_c8.hex_f8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02553
import Theorems.hex_6a.hex_9e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02554
import Theorems.hex_e7.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02555
import Theorems.hex_86.hex_a8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02556
import Theorems.hex_e6.hex_d5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02557
import Theorems.hex_1f.hex_63.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02558
import Theorems.hex_f2.hex_0f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02559
import Theorems.hex_2b.hex_61.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02560
import Theorems.hex_05.hex_e2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02561
import Theorems.hex_f9.hex_f8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02562
import Theorems.hex_cf.hex_05.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02563
import Theorems.hex_74.hex_81.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02564
import Theorems.hex_b4.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02565
import Theorems.hex_31.hex_16.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02566
import Theorems.hex_48.hex_bc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02567
import Theorems.hex_ac.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02568
import Theorems.hex_bc.hex_a7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02569
import Theorems.hex_9f.hex_c3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02570
import Theorems.hex_5c.hex_6a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02571
import Theorems.hex_d9.hex_a5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02572
import Theorems.hex_3f.hex_c6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02573
import Theorems.hex_fe.hex_a1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02574
import Theorems.hex_d5.hex_98.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02575
import Theorems.hex_3d.hex_8f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02576
import Theorems.hex_ef.hex_eb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02577
import Theorems.hex_b6.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02578
import Theorems.hex_d6.hex_ef.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02579
import Theorems.hex_72.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02580
import Theorems.hex_42.hex_2c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02581
import Theorems.hex_9a.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02582
import Theorems.hex_91.hex_95.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02583
import Theorems.hex_38.hex_a3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02584
import Theorems.hex_60.hex_c7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02585
import Theorems.hex_8b.hex_24.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02586
import Theorems.hex_80.hex_25.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02587
import Theorems.hex_c6.hex_de.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02588
import Theorems.hex_a5.hex_d6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02589
import Theorems.hex_b2.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02590
import Theorems.hex_02.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02591
import Theorems.hex_45.hex_85.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02592
import Theorems.hex_db.hex_ab.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02593
import Theorems.hex_6d.hex_f5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02594
import Theorems.hex_be.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02595
import Theorems.hex_63.hex_6a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02596
import Theorems.hex_10.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02597
import Theorems.hex_be.hex_c9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02598
import Theorems.hex_22.hex_a2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02599
import Theorems.hex_b7.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02600

theorem solution (n : Nat)
    (hn : 4989560667149 < n) (hupper : n <= 5645912403713) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_5307600442763 : n ≤ 5307600442763 then
    if h_5139768356659 : n ≤ 5139768356659 then
      if h_5064107624269 : n ≤ 5064107624269 then
        if h_5026695954187 : n ≤ 5026695954187 then
          if h_5001908513291 : n ≤ 5001908513291 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02551 n (by omega) (by omega)
          else
            if h_5014286917039 : n ≤ 5014286917039 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02552 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02553 n (by omega) (by omega)
        else
          if h_5039135700433 : n ≤ 5039135700433 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02554 n (by omega) (by omega)
          else
            if h_5051606231741 : n ≤ 5051606231741 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02555 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02556 n (by omega) (by omega)
      else
        if h_5101797734393 : n ≤ 5101797734393 then
          if h_5076639954521 : n ≤ 5076639954521 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02557 n (by omega) (by omega)
          else
            if h_5089203298987 : n ≤ 5089203298987 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02558 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02559 n (by omega) (by omega)
        else
          if h_5114423337713 : n ≤ 5114423337713 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02560 n (by omega) (by omega)
          else
            if h_5127080186003 : n ≤ 5127080186003 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02561 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02562 n (by omega) (by omega)
    else
      if h_5216559504743 : n ≤ 5216559504743 then
        if h_5178021578987 : n ≤ 5178021578987 then
          if h_5152487927233 : n ≤ 5152487927233 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02563 n (by omega) (by omega)
          else
            if h_5165238975409 : n ≤ 5165238975409 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02564 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02565 n (by omega) (by omega)
        else
          if h_5190835816213 : n ≤ 5190835816213 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02566 n (by omega) (by omega)
          else
            if h_5203681765313 : n ≤ 5203681765313 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02567 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02568 n (by omega) (by omega)
      else
        if h_5255384252509 : n ≤ 5255384252509 then
          if h_5229469113157 : n ≤ 5229469113157 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02569 n (by omega) (by omega)
          else
            if h_5242410669409 : n ≤ 5242410669409 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02570 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02571 n (by omega) (by omega)
        else
          if h_5281427816867 : n ≤ 5281427816867 then
            if h_5268389941921 : n ≤ 5268389941921 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02572 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02573 n (by omega) (by omega)
          else
            if h_5294497957241 : n ≤ 5294497957241 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02574 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02575 n (by omega) (by omega)
  else
    if h_5467382526367 : n ≤ 5467382526367 then
      if h_5386899100391 : n ≤ 5386899100391 then
        if h_5347102771607 : n ≤ 5347102771607 then
          if h_5320735353419 : n ≤ 5320735353419 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02576 n (by omega) (by omega)
          else
            if h_5333902769567 : n ≤ 5333902769567 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02577 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02578 n (by omega) (by omega)
        else
          if h_5360335440139 : n ≤ 5360335440139 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02579 n (by omega) (by omega)
          else
            if h_5373600856073 : n ≤ 5373600856073 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02580 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02581 n (by omega) (by omega)
      else
        if h_5426991617083 : n ≤ 5426991617083 then
          if h_5400230254231 : n ≤ 5400230254231 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02582 n (by omega) (by omega)
          else
            if h_5413594399261 : n ≤ 5413594399261 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02583 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02584 n (by omega) (by omega)
        else
          if h_5440421989451 : n ≤ 5440421989451 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02585 n (by omega) (by omega)
          else
            if h_5453885598457 : n ≤ 5453885598457 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02586 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02587 n (by omega) (by omega)
    else
      if h_5549068421719 : n ≤ 5549068421719 then
        if h_5508074048777 : n ≤ 5508074048777 then
          if h_5480912855611 : n ≤ 5480912855611 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02588 n (by omega) (by omega)
          else
            if h_5494476668701 : n ≤ 5494476668701 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02589 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02590 n (by omega) (by omega)
        else
          if h_5521705078723 : n ≤ 5521705078723 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02591 n (by omega) (by omega)
          else
            if h_5535369841871 : n ≤ 5535369841871 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02592 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02593 n (by omega) (by omega)
      else
        if h_5590367899343 : n ≤ 5590367899343 then
          if h_5562800901923 : n ≤ 5562800901923 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02594 n (by omega) (by omega)
          else
            if h_5576567366443 : n ≤ 5576567366443 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02595 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02596 n (by omega) (by omega)
        else
          if h_5618071507583 : n ≤ 5618071507583 then
            if h_5604202584859 : n ≤ 5604202584859 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02597 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02598 n (by omega) (by omega)
          else
            if h_5631974752267 : n ≤ 5631974752267 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02599 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02600 n (by omega) (by omega)
