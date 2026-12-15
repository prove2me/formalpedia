-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp032
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:25.260142+00:00
-- url     : https://prove2.me/submissions/bbc836c8-0c08-486c-90c6-c2ea92a0e7c2

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_9c.hex_cf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01551
import Theorems.hex_18.hex_4b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01552
import Theorems.hex_13.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01553
import Theorems.hex_97.hex_65.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01554
import Theorems.hex_ed.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01555
import Theorems.hex_7b.hex_d9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01556
import Theorems.hex_6d.hex_a3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01557
import Theorems.hex_7a.hex_85.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01558
import Theorems.hex_40.hex_2d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01559
import Theorems.hex_85.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01560
import Theorems.hex_72.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01561
import Theorems.hex_6d.hex_30.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01562
import Theorems.hex_f7.hex_e1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01563
import Theorems.hex_37.hex_63.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01564
import Theorems.hex_4e.hex_ac.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01565
import Theorems.hex_c7.hex_2c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01566
import Theorems.hex_d4.hex_ce.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01567
import Theorems.hex_cb.hex_8b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01568
import Theorems.hex_39.hex_ea.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01569
import Theorems.hex_86.hex_10.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01570
import Theorems.hex_a9.hex_90.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01571
import Theorems.hex_4e.hex_8b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01572
import Theorems.hex_4c.hex_de.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01573
import Theorems.hex_ee.hex_f3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01574
import Theorems.hex_86.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01575
import Theorems.hex_66.hex_dd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01576
import Theorems.hex_8b.hex_36.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01577
import Theorems.hex_3f.hex_20.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01578
import Theorems.hex_ca.hex_2a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01579
import Theorems.hex_0f.hex_51.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01580
import Theorems.hex_ce.hex_73.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01581
import Theorems.hex_f8.hex_64.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01582
import Theorems.hex_3a.hex_6a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01583
import Theorems.hex_bb.hex_20.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01584
import Theorems.hex_b5.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01585
import Theorems.hex_8c.hex_d0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01586
import Theorems.hex_8f.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01587
import Theorems.hex_eb.hex_c6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01588
import Theorems.hex_1c.hex_d4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01589
import Theorems.hex_76.hex_a6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01590
import Theorems.hex_96.hex_4a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01591
import Theorems.hex_83.hex_4b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01592
import Theorems.hex_28.hex_55.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01593
import Theorems.hex_94.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01594
import Theorems.hex_61.hex_90.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01595
import Theorems.hex_e6.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01596
import Theorems.hex_1f.hex_73.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01597
import Theorems.hex_d9.hex_ef.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01598
import Theorems.hex_d8.hex_27.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01599
import Theorems.hex_7c.hex_e7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01600

theorem solution (n : Nat)
    (hn : 401493320309 < n) (hupper : n <= 455423937959) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_427601412241 : n ≤ 427601412241 then
    if h_413818141169 : n ≤ 413818141169 then
      if h_407608720423 : n ≤ 407608720423 then
        if h_404539358017 : n ≤ 404539358017 then
          if h_402506085689 : n ≤ 402506085689 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01551 n (by omega) (by omega)
          else
            if h_403521429361 : n ≤ 403521429361 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01552 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01553 n (by omega) (by omega)
        else
          if h_405559878323 : n ≤ 405559878323 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01554 n (by omega) (by omega)
          else
            if h_406582996903 : n ≤ 406582996903 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01555 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01556 n (by omega) (by omega)
      else
        if h_410701587509 : n ≤ 410701587509 then
          if h_408637055509 : n ≤ 408637055509 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01557 n (by omega) (by omega)
          else
            if h_409668008963 : n ≤ 409668008963 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01558 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01559 n (by omega) (by omega)
        else
          if h_411737797879 : n ≤ 411737797879 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01560 n (by omega) (by omega)
          else
            if h_412776646837 : n ≤ 412776646837 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01561 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01562 n (by omega) (by omega)
    else
      if h_420123041539 : n ≤ 420123041539 then
        if h_416958564331 : n ≤ 416958564331 then
          if h_414862287647 : n ≤ 414862287647 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01563 n (by omega) (by omega)
          else
            if h_415909093109 : n ≤ 415909093109 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01564 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01565 n (by omega) (by omega)
        else
          if h_418010708249 : n ≤ 418010708249 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01566 n (by omega) (by omega)
          else
            if h_419065531699 : n ≤ 419065531699 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01567 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01568 n (by omega) (by omega)
      else
        if h_423311758757 : n ≤ 423311758757 then
          if h_421183244719 : n ≤ 421183244719 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01569 n (by omega) (by omega)
          else
            if h_422246148151 : n ≤ 422246148151 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01570 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01571 n (by omega) (by omega)
        else
          if h_425451129247 : n ≤ 425451129247 then
            if h_424380083447 : n ≤ 424380083447 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01572 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01573 n (by omega) (by omega)
          else
            if h_426524903201 : n ≤ 426524903201 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01574 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01575 n (by omega) (by omega)
  else
    if h_440735436829 : n ≤ 440735436829 then
      if h_434118298729 : n ≤ 434118298729 then
        if h_430847420389 : n ≤ 430847420389 then
          if h_428680663457 : n ≤ 428680663457 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01576 n (by omega) (by omega)
          else
            if h_429762663727 : n ≤ 429762663727 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01577 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01578 n (by omega) (by omega)
        else
          if h_431934940279 : n ≤ 431934940279 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01579 n (by omega) (by omega)
          else
            if h_433025230747 : n ≤ 433025230747 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01580 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01581 n (by omega) (by omega)
      else
        if h_437414239621 : n ≤ 437414239621 then
          if h_435214151483 : n ≤ 435214151483 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01582 n (by omega) (by omega)
          else
            if h_436312796021 : n ≤ 436312796021 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01583 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01584 n (by omega) (by omega)
        else
          if h_438518489483 : n ≤ 438518489483 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01585 n (by omega) (by omega)
          else
            if h_439625552783 : n ≤ 439625552783 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01586 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01587 n (by omega) (by omega)
    else
      if h_447454383097 : n ≤ 447454383097 then
        if h_444082085743 : n ≤ 444082085743 then
          if h_441848148823 : n ≤ 441848148823 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01588 n (by omega) (by omega)
          else
            if h_442963696027 : n ≤ 442963696027 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01589 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01590 n (by omega) (by omega)
        else
          if h_445203325289 : n ≤ 445203325289 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01591 n (by omega) (by omega)
          else
            if h_446327421949 : n ≤ 446327421949 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01592 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01593 n (by omega) (by omega)
      else
        if h_450852527207 : n ≤ 450852527207 then
          if h_448584216109 : n ≤ 448584216109 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01594 n (by omega) (by omega)
          else
            if h_449716928333 : n ≤ 449716928333 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01595 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01596 n (by omega) (by omega)
        else
          if h_453132414619 : n ≤ 453132414619 then
            if h_451991020157 : n ≤ 451991020157 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01597 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01598 n (by omega) (by omega)
          else
            if h_454276718057 : n ≤ 454276718057 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01599 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01600 n (by omega) (by omega)
