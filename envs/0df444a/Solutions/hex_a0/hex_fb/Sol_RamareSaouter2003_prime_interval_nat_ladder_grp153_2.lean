-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp153
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:02.087117+00:00
-- url     : https://prove2.me/submissions/5bec26c9-355b-4ece-afcc-d4fcbaf69879

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_56.hex_a8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07591
import Theorems.hex_b3.hex_f3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07592
import Theorems.hex_0a.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07593
import Theorems.hex_1d.hex_62.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07594
import Theorems.hex_0d.hex_59.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07595
import Theorems.hex_1f.hex_cf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07596
import Theorems.hex_a7.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07597
import Theorems.hex_61.hex_51.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07598
import Theorems.hex_1d.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07599
import Theorems.hex_5c.hex_ff.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07600
import Theorems.hex_9e.hex_39.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07601
import Theorems.hex_50.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07602
import Theorems.hex_ea.hex_51.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07603
import Theorems.hex_ba.hex_6b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07604
import Theorems.hex_0b.hex_af.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07605
import Theorems.hex_ba.hex_41.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07606
import Theorems.hex_e4.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07607
import Theorems.hex_3b.hex_94.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07608
import Theorems.hex_ec.hex_13.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07609
import Theorems.hex_c2.hex_fc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07610
import Theorems.hex_36.hex_a6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07611
import Theorems.hex_2c.hex_90.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07612
import Theorems.hex_33.hex_22.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07613
import Theorems.hex_31.hex_e5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07614
import Theorems.hex_c9.hex_7d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07615
import Theorems.hex_e5.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07616
import Theorems.hex_08.hex_ab.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07617
import Theorems.hex_04.hex_37.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07618
import Theorems.hex_b4.hex_52.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07619
import Theorems.hex_7f.hex_cf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07620
import Theorems.hex_e3.hex_22.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07621
import Theorems.hex_be.hex_d5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07622
import Theorems.hex_93.hex_76.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07623
import Theorems.hex_c2.hex_4c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07624
import Theorems.hex_d3.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07625
import Theorems.hex_23.hex_64.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07626
import Theorems.hex_57.hex_96.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07627
import Theorems.hex_8c.hex_8d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07628
import Theorems.hex_5d.hex_4b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07629
import Theorems.hex_1f.hex_1d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07630
import Theorems.hex_14.hex_be.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07631
import Theorems.hex_ff.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07632
import Theorems.hex_a7.hex_d8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07633
import Theorems.hex_fd.hex_5e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07634
import Theorems.hex_89.hex_b5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07635
import Theorems.hex_74.hex_ad.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07636
import Theorems.hex_be.hex_8d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07637
import Theorems.hex_4e.hex_41.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07638
import Theorems.hex_2e.hex_f2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07639

theorem solution (n : Nat)
    (hn : 4710784340673854327 < n) (hupper : n <= 5410770793340726459) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_5041528889912863657 : n ≤ 5041528889912863657 then
    if h_4873351776020099033 : n ≤ 4873351776020099033 then
      if h_4791378463081164001 : n ≤ 4791378463081164001 then
        if h_4750910467328713921 : n ≤ 4750910467328713921 then
          if h_4724122015954834501 : n ≤ 4724122015954834501 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07591 n (by omega) (by omega)
          else
            if h_4737497330260709041 : n ≤ 4737497330260709041 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07592 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07593 n (by omega) (by omega)
        else
          if h_4764361699591794217 : n ≤ 4764361699591794217 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07594 n (by omega) (by omega)
          else
            if h_4777850990018526991 : n ≤ 4777850990018526991 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07595 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07596 n (by omega) (by omega)
      else
        if h_4832191304097585511 : n ≤ 4832191304097585511 then
          if h_4804944296629470739 : n ≤ 4804944296629470739 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07597 n (by omega) (by omega)
          else
            if h_4818548510157171707 : n ≤ 4818548510157171707 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07598 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07599 n (by omega) (by omega)
        else
          if h_4845872707424919347 : n ≤ 4845872707424919347 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07600 n (by omega) (by omega)
          else
            if h_4859592841686047557 : n ≤ 4859592841686047557 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07601 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07602 n (by omega) (by omega)
    else
      if h_4956726958903171477 : n ≤ 4956726958903171477 then
        if h_4914862680786961921 : n ≤ 4914862680786961921 then
          if h_4887149725317384647 : n ≤ 4887149725317384647 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07603 n (by omega) (by omega)
          else
            if h_4900986608433156079 : n ≤ 4900986608433156079 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07604 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07605 n (by omega) (by omega)
        else
          if h_4928777901097816273 : n ≤ 4928777901097816273 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07606 n (by omega) (by omega)
          else
            if h_4942732672592113873 : n ≤ 4942732672592113873 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07607 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07608 n (by omega) (by omega)
      else
        if h_4998947988777807587 : n ≤ 4998947988777807587 then
          if h_4970760924540779077 : n ≤ 4970760924540779077 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07609 n (by omega) (by omega)
          else
            if h_4984834573113962113 : n ≤ 4984834573113962113 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07610 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07611 n (by omega) (by omega)
        else
          if h_5013101538150222091 : n ≤ 5013101538150222091 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07612 n (by omega) (by omega)
          else
            if h_5027295104675623457 : n ≤ 5027295104675623457 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07613 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07614 n (by omega) (by omega)
  else
    if h_5215510021566622079 : n ≤ 5215510021566622079 then
      if h_5127781603859130497 : n ≤ 5127781603859130497 then
        if h_5084472332115063821 : n ≤ 5084472332115063821 then
          if h_5055802844318206913 : n ≤ 5055802844318206913 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07615 n (by omega) (by omega)
          else
            if h_5070117337030824443 : n ≤ 5070117337030824443 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07616 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07617 n (by omega) (by omega)
        else
          if h_5098867969762125179 : n ≤ 5098867969762125179 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07618 n (by omega) (by omega)
          else
            if h_5113304286336275801 : n ≤ 5113304286336275801 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07619 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07620 n (by omega) (by omega)
      else
        if h_5171459787823361887 : n ≤ 5171459787823361887 then
          if h_5142299791518319411 : n ≤ 5142299791518319411 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07621 n (by omega) (by omega)
          else
            if h_5156859153843811283 : n ≤ 5156859153843811283 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07622 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07623 n (by omega) (by omega)
        else
          if h_5186101753479872783 : n ≤ 5186101753479872783 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07624 n (by omega) (by omega)
          else
            if h_5200785070034863717 : n ≤ 5200785070034863717 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07625 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07626 n (by omega) (by omega)
    else
      if h_5304739415369836259 : n ≤ 5304739415369836259 then
        if h_5259935525525974703 : n ≤ 5259935525525974703 then
          if h_5230276710055359223 : n ≤ 5230276710055359223 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07627 n (by omega) (by omega)
          else
            if h_5245085101117156891 : n ≤ 5245085101117156891 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07628 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07629 n (by omega) (by omega)
        else
          if h_5274827953392114437 : n ≤ 5274827953392114437 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07630 n (by omega) (by omega)
          else
            if h_5289762556581230083 : n ≤ 5289762556581230083 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07631 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07632 n (by omega) (by omega)
      else
        if h_5349924297334533179 : n ≤ 5349924297334533179 then
          if h_5319758503852413839 : n ≤ 5319758503852413839 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07633 n (by omega) (by omega)
          else
            if h_5334819948659027459 : n ≤ 5334819948659027459 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07634 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07635 n (by omega) (by omega)
        else
          if h_5380261626360115307 : n ≤ 5380261626360115307 then
            if h_5365071571255117121 : n ≤ 5365071571255117121 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07636 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07637 n (by omega) (by omega)
          else
            if h_5395494770555674079 : n ≤ 5395494770555674079 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07638 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07639 n (by omega) (by omega)
