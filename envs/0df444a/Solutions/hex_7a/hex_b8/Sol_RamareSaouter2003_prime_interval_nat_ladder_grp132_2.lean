-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp132
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:20.734798+00:00
-- url     : https://prove2.me/submissions/3bad1b12-1b69-4f92-922a-0748b836e78f

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_5b.hex_25.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06551
import Theorems.hex_86.hex_62.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06552
import Theorems.hex_b7.hex_2b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06553
import Theorems.hex_32.hex_4a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06554
import Theorems.hex_ad.hex_7c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06555
import Theorems.hex_68.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06556
import Theorems.hex_d1.hex_fc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06557
import Theorems.hex_62.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06558
import Theorems.hex_02.hex_9a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06559
import Theorems.hex_3a.hex_e2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06560
import Theorems.hex_1e.hex_6e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06561
import Theorems.hex_82.hex_12.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06562
import Theorems.hex_59.hex_b6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06563
import Theorems.hex_5a.hex_35.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06564
import Theorems.hex_43.hex_76.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06565
import Theorems.hex_91.hex_e3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06566
import Theorems.hex_9b.hex_fc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06567
import Theorems.hex_38.hex_11.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06568
import Theorems.hex_2d.hex_65.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06569
import Theorems.hex_62.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06570
import Theorems.hex_32.hex_dc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06571
import Theorems.hex_e4.hex_28.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06572
import Theorems.hex_42.hex_6e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06573
import Theorems.hex_a4.hex_01.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06574
import Theorems.hex_d4.hex_1c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06575
import Theorems.hex_07.hex_3e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06576
import Theorems.hex_5a.hex_f8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06577
import Theorems.hex_84.hex_47.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06578
import Theorems.hex_9e.hex_d3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06579
import Theorems.hex_b3.hex_cc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06580
import Theorems.hex_3f.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06581
import Theorems.hex_58.hex_1c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06582
import Theorems.hex_d5.hex_a5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06583
import Theorems.hex_c7.hex_e1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06584
import Theorems.hex_ca.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06585
import Theorems.hex_36.hex_a7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06586
import Theorems.hex_f9.hex_6f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06587
import Theorems.hex_fa.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06588
import Theorems.hex_5b.hex_2f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06589
import Theorems.hex_5f.hex_fd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06590
import Theorems.hex_2e.hex_04.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06591
import Theorems.hex_00.hex_52.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06592
import Theorems.hex_e7.hex_86.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06593
import Theorems.hex_69.hex_be.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06594
import Theorems.hex_81.hex_fc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06595
import Theorems.hex_a8.hex_95.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06596
import Theorems.hex_d8.hex_32.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06597
import Theorems.hex_4b.hex_fc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06598
import Theorems.hex_67.hex_fc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06599
import Theorems.hex_1b.hex_2a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06600

theorem solution (n : Nat)
    (hn : 248949425222306737 < n) (hupper : n <= 286750217619026779) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_267182183919043499 : n ≤ 267182183919043499 then
    if h_257540349369898337 : n ≤ 257540349369898337 then
      if h_253208464354757447 : n ≤ 253208464354757447 then
        if h_251069906164634153 : n ≤ 251069906164634153 then
          if h_249654236715007459 : n ≤ 249654236715007459 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06551 n (by omega) (by omega)
          else
            if h_250361062268769719 : n ≤ 250361062268769719 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06552 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06553 n (by omega) (by omega)
        else
          if h_251780738583830873 : n ≤ 251780738583830873 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06554 n (by omega) (by omega)
          else
            if h_252493584884170009 : n ≤ 252493584884170009 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06555 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06556 n (by omega) (by omega)
      else
        if h_255365241386645681 : n ≤ 255365241386645681 then
          if h_253925373327315887 : n ≤ 253925373327315887 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06557 n (by omega) (by omega)
          else
            if h_254644267624728391 : n ≤ 254644267624728391 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06558 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06559 n (by omega) (by omega)
        else
          if h_256088252517850783 : n ≤ 256088252517850783 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06560 n (by omega) (by omega)
          else
            if h_256813259714555801 : n ≤ 256813259714555801 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06561 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06562 n (by omega) (by omega)
    else
      if h_261946431432146369 : n ≤ 261946431432146369 then
        if h_259734036380638789 : n ≤ 259734036380638789 then
          if h_258269496390091253 : n ≤ 258269496390091253 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06563 n (by omega) (by omega)
          else
            if h_259000735810820537 : n ≤ 259000735810820537 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06564 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06565 n (by omega) (by omega)
        else
          if h_260469413667902729 : n ≤ 260469413667902729 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06566 n (by omega) (by omega)
          else
            if h_261206878210406861 : n ≤ 261206878210406861 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06567 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06568 n (by omega) (by omega)
      else
        if h_264177647732856593 : n ≤ 264177647732856593 then
          if h_262688065396293217 : n ≤ 262688065396293217 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06569 n (by omega) (by omega)
          else
            if h_263431814332439161 : n ≤ 263431814332439161 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06570 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06571 n (by omega) (by omega)
        else
          if h_265675666027804871 : n ≤ 265675666027804871 then
            if h_264925583420199827 : n ≤ 264925583420199827 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06572 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06573 n (by omega) (by omega)
          else
            if h_266427873308101331 : n ≤ 266427873308101331 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06574 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06575 n (by omega) (by omega)
  else
    if h_276402330827677979 : n ≤ 276402330827677979 then
      if h_271753144015351217 : n ≤ 271753144015351217 then
        if h_269457948212281639 : n ≤ 269457948212281639 then
          if h_267938658224437859 : n ≤ 267938658224437859 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06576 n (by omega) (by omega)
          else
            if h_268697213687901221 : n ≤ 268697213687901221 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06577 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06578 n (by omega) (by omega)
        else
          if h_270220854903685337 : n ≤ 270220854903685337 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06579 n (by omega) (by omega)
          else
            if h_270985922815714087 : n ≤ 270985922815714087 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06580 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06581 n (by omega) (by omega)
      else
        if h_274067920779932107 : n ≤ 274067920779932107 then
          if h_272522556598987091 : n ≤ 272522556598987091 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06582 n (by omega) (by omega)
          else
            if h_273294142058659847 : n ≤ 273294142058659847 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06583 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06584 n (by omega) (by omega)
        else
          if h_274843822979945399 : n ≤ 274843822979945399 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06585 n (by omega) (by omega)
          else
            if h_275621973797943533 : n ≤ 275621973797943533 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06586 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06587 n (by omega) (by omega)
    else
      if h_281130967633057709 : n ≤ 281130967633057709 then
        if h_278756620212199357 : n ≤ 278756620212199357 then
          if h_277184895500835589 : n ≤ 277184895500835589 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06588 n (by omega) (by omega)
          else
            if h_277969656727198187 : n ≤ 277969656727198187 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06589 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06590 n (by omega) (by omega)
        else
          if h_279545860384824217 : n ≤ 279545860384824217 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06591 n (by omega) (by omega)
          else
            if h_280337301626853017 : n ≤ 280337301626853017 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06592 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06593 n (by omega) (by omega)
      else
        if h_283525613971630421 : n ≤ 283525613971630421 then
          if h_281926929063038461 : n ≤ 281926929063038461 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06594 n (by omega) (by omega)
          else
            if h_282725142891354277 : n ≤ 282725142891354277 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06595 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06596 n (by omega) (by omega)
        else
          if h_285133363989083483 : n ≤ 285133363989083483 then
            if h_284328354505602839 : n ≤ 284328354505602839 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06597 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06598 n (by omega) (by omega)
          else
            if h_285940637601732833 : n ≤ 285940637601732833 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06599 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06600 n (by omega) (by omega)
