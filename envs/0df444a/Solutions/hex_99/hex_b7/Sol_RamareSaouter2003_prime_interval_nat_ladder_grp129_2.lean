-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp129
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:33.513838+00:00
-- url     : https://prove2.me/submissions/d72a494a-a166-482b-bb00-9153b942d72e

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_fd.hex_56.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06401
import Theorems.hex_8d.hex_7b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06402
import Theorems.hex_8c.hex_65.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06403
import Theorems.hex_3e.hex_51.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06404
import Theorems.hex_b9.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06405
import Theorems.hex_02.hex_2e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06406
import Theorems.hex_76.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06407
import Theorems.hex_9a.hex_02.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06408
import Theorems.hex_f1.hex_0a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06409
import Theorems.hex_17.hex_51.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06410
import Theorems.hex_99.hex_8e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06411
import Theorems.hex_c7.hex_7d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06412
import Theorems.hex_66.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06413
import Theorems.hex_2b.hex_98.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06414
import Theorems.hex_04.hex_d6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06415
import Theorems.hex_d1.hex_db.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06416
import Theorems.hex_ee.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06417
import Theorems.hex_83.hex_8d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06418
import Theorems.hex_90.hex_d6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06419
import Theorems.hex_7b.hex_ca.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06420
import Theorems.hex_79.hex_32.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06421
import Theorems.hex_9d.hex_6b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06422
import Theorems.hex_b5.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06423
import Theorems.hex_4c.hex_50.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06424
import Theorems.hex_68.hex_f4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06425
import Theorems.hex_5f.hex_4d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06426
import Theorems.hex_d3.hex_f0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06427
import Theorems.hex_bb.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06428
import Theorems.hex_b8.hex_a7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06429
import Theorems.hex_54.hex_89.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06430
import Theorems.hex_61.hex_bc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06431
import Theorems.hex_34.hex_84.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06432
import Theorems.hex_31.hex_2c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06433
import Theorems.hex_d4.hex_e2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06434
import Theorems.hex_fb.hex_52.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06435
import Theorems.hex_09.hex_a6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06436
import Theorems.hex_ea.hex_90.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06437
import Theorems.hex_bb.hex_da.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06438
import Theorems.hex_44.hex_2a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06439
import Theorems.hex_f5.hex_05.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06440
import Theorems.hex_a5.hex_2b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06441
import Theorems.hex_3a.hex_9d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06442
import Theorems.hex_8e.hex_bb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06443
import Theorems.hex_ae.hex_49.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06444
import Theorems.hex_89.hex_ca.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06445
import Theorems.hex_bd.hex_8e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06446
import Theorems.hex_61.hex_00.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06447
import Theorems.hex_b3.hex_12.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06448
import Theorems.hex_1d.hex_95.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06449
import Theorems.hex_53.hex_1e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06450

theorem solution (n : Nat)
    (hn : 162905024672217103 < n) (hupper : n <= 187640393798056393) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_174835680087082969 : n ≤ 174835680087082969 then
    if h_168526448901718333 : n ≤ 168526448901718333 then
      if h_165691929601239523 : n ≤ 165691929601239523 then
        if h_164292555518854963 : n ≤ 164292555518854963 then
          if h_163366221525658421 : n ≤ 163366221525658421 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06401 n (by omega) (by omega)
          else
            if h_163828717111792561 : n ≤ 163828717111792561 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06402 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06403 n (by omega) (by omega)
        else
          if h_164757716077162889 : n ≤ 164757716077162889 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06404 n (by omega) (by omega)
          else
            if h_165224135789774839 : n ≤ 165224135789774839 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06405 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06406 n (by omega) (by omega)
      else
        if h_167103136746087803 : n ≤ 167103136746087803 then
          if h_166160980593375589 : n ≤ 166160980593375589 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06407 n (by omega) (by omega)
          else
            if h_166631387732040983 : n ≤ 166631387732040983 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06408 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06409 n (by omega) (by omega)
        else
          if h_167576232098240813 : n ≤ 167576232098240813 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06410 n (by omega) (by omega)
          else
            if h_168050666097729643 : n ≤ 168050666097729643 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06411 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06412 n (by omega) (by omega)
    else
      if h_171409631436145471 : n ≤ 171409631436145471 then
        if h_169961920661139917 : n ≤ 169961920661139917 then
          if h_169003571059707089 : n ≤ 169003571059707089 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06413 n (by omega) (by omega)
          else
            if h_169482067543548611 : n ≤ 169482067543548611 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06414 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06415 n (by omega) (by omega)
        else
          if h_170443126724287799 : n ≤ 170443126724287799 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06416 n (by omega) (by omega)
          else
            if h_170925691886945087 : n ≤ 170925691886945087 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06417 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06418 n (by omega) (by omega)
      else
        if h_172869611132142713 : n ≤ 172869611132142713 then
          if h_171894910196906657 : n ≤ 171894910196906657 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06419 n (by omega) (by omega)
          else
            if h_172381548316383001 : n ≤ 172381548316383001 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06420 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06421 n (by omega) (by omega)
        else
          if h_173849859576097891 : n ≤ 173849859576097891 then
            if h_173359037522266009 : n ≤ 173359037522266009 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06422 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06423 n (by omega) (by omega)
          else
            if h_174342065275659607 : n ≤ 174342065275659607 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06424 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06425 n (by omega) (by omega)
  else
    if h_180869019075482587 : n ≤ 180869019075482587 then
      if h_177826775766480011 : n ≤ 177826775766480011 then
        if h_176324875929651751 : n ≤ 176324875929651751 then
          if h_175330666807345733 : n ≤ 175330666807345733 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06426 n (by omega) (by omega)
          else
            if h_175827056022172993 : n ≤ 175827056022172993 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06427 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06428 n (by omega) (by omega)
        else
          if h_176824100088532129 : n ≤ 176824100088532129 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06429 n (by omega) (by omega)
          else
            if h_177324732380851169 : n ≤ 177324732380851169 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06430 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06431 n (by omega) (by omega)
      else
        if h_179341480201926517 : n ≤ 179341480201926517 then
          if h_178330250954484053 : n ≤ 178330250954484053 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06432 n (by omega) (by omega)
          else
            if h_178835143252642823 : n ≤ 178835143252642823 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06433 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06434 n (by omega) (by omega)
        else
          if h_179849208940090999 : n ≤ 179849208940090999 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06435 n (by omega) (by omega)
          else
            if h_180358383285641089 : n ≤ 180358383285641089 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06436 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06437 n (by omega) (by omega)
    else
      if h_183963345397321297 : n ≤ 183963345397321297 then
        if h_182409644589022789 : n ≤ 182409644589022789 then
          if h_181381106664658027 : n ≤ 181381106664658027 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06438 n (by omega) (by omega)
          else
            if h_181894645782480061 : n ≤ 181894645782480061 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06439 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06440 n (by omega) (by omega)
        else
          if h_182926065115076957 : n ≤ 182926065115076957 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06441 n (by omega) (by omega)
          else
            if h_183443983185960859 : n ≤ 183443983185960859 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06442 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06443 n (by omega) (by omega)
      else
        if h_185530337266364219 : n ≤ 185530337266364219 then
          if h_184484200301559911 : n ≤ 184484200301559911 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06444 n (by omega) (by omega)
          else
            if h_185006527869827119 : n ≤ 185006527869827119 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06445 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06446 n (by omega) (by omega)
        else
          if h_186582395147301397 : n ≤ 186582395147301397 then
            if h_186055619564288681 : n ≤ 186055619564288681 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06447 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06448 n (by omega) (by omega)
          else
            if h_187110648947561513 : n ≤ 187110648947561513 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06449 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06450 n (by omega) (by omega)
