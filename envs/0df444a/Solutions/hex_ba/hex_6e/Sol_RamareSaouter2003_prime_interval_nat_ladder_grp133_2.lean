-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp133
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:20.759991+00:00
-- url     : https://prove2.me/submissions/2b1ddca8-0d64-439c-bd47-39a3dd1e66e8

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_c2.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06601
import Theorems.hex_37.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06602
import Theorems.hex_d7.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06603
import Theorems.hex_b3.hex_a8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06604
import Theorems.hex_4a.hex_34.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06605
import Theorems.hex_4b.hex_d5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06606
import Theorems.hex_af.hex_b3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06607
import Theorems.hex_8c.hex_ef.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06608
import Theorems.hex_1f.hex_9f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06609
import Theorems.hex_75.hex_2c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06610
import Theorems.hex_42.hex_4b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06611
import Theorems.hex_db.hex_81.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06612
import Theorems.hex_48.hex_89.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06613
import Theorems.hex_c1.hex_86.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06614
import Theorems.hex_e3.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06615
import Theorems.hex_a9.hex_d7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06616
import Theorems.hex_6e.hex_95.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06617
import Theorems.hex_b1.hex_b4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06618
import Theorems.hex_03.hex_79.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06619
import Theorems.hex_a4.hex_ac.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06620
import Theorems.hex_32.hex_65.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06621
import Theorems.hex_45.hex_b6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06622
import Theorems.hex_c8.hex_48.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06623
import Theorems.hex_78.hex_1b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06624
import Theorems.hex_1d.hex_6e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06625
import Theorems.hex_a3.hex_8c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06626
import Theorems.hex_3b.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06627
import Theorems.hex_f1.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06628
import Theorems.hex_94.hex_24.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06629
import Theorems.hex_ef.hex_43.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06630
import Theorems.hex_41.hex_50.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06631
import Theorems.hex_8c.hex_9a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06632
import Theorems.hex_4f.hex_72.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06633
import Theorems.hex_fe.hex_3b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06634
import Theorems.hex_f3.hex_c8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06635
import Theorems.hex_d4.hex_e5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06636
import Theorems.hex_e1.hex_fd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06637
import Theorems.hex_fb.hex_61.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06638
import Theorems.hex_26.hex_d9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06639
import Theorems.hex_7f.hex_e2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06640
import Theorems.hex_d7.hex_02.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06641
import Theorems.hex_9c.hex_0b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06642
import Theorems.hex_22.hex_a9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06643
import Theorems.hex_c1.hex_76.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06644
import Theorems.hex_9a.hex_73.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06645
import Theorems.hex_d1.hex_77.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06646
import Theorems.hex_86.hex_37.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06647
import Theorems.hex_23.hex_8f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06648
import Theorems.hex_a0.hex_01.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06649
import Theorems.hex_60.hex_f8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06650

theorem solution (n : Nat)
    (hn : 286750217619026779 < n) (hupper : n <= 330290864187526579) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_307751548060408073 : n ≤ 307751548060408073 then
    if h_296645691562227547 : n ≤ 296645691562227547 then
      if h_291655988866925237 : n ≤ 291655988866925237 then
        if h_289192684046582663 : n ≤ 289192684046582663 then
          if h_287562089616332627 : n ≤ 287562089616332627 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06601 n (by omega) (by omega)
          else
            if h_288376213470619403 : n ≤ 288376213470619403 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06602 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06603 n (by omega) (by omega)
        else
          if h_290011458156537527 : n ≤ 290011458156537527 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06604 n (by omega) (by omega)
          else
            if h_290832559874284993 : n ≤ 290832559874284993 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06605 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06606 n (by omega) (by omega)
      else
        if h_294140256220419533 : n ≤ 294140256220419533 then
          if h_292481717551354337 : n ≤ 292481717551354337 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06607 n (by omega) (by omega)
          else
            if h_293309817969889183 : n ≤ 293309817969889183 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06608 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06609 n (by omega) (by omega)
        else
          if h_294973019745944279 : n ≤ 294973019745944279 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06610 n (by omega) (by omega)
          else
            if h_295808173341289607 : n ≤ 295808173341289607 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06611 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06612 n (by omega) (by omega)
    else
      if h_301720814559769511 : n ≤ 301720814559769511 then
        if h_299172492347599357 : n ≤ 299172492347599357 then
          if h_297485583907704167 : n ≤ 297485583907704167 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06613 n (by omega) (by omega)
          else
            if h_298327854239127569 : n ≤ 298327854239127569 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06614 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06615 n (by omega) (by omega)
        else
          if h_300019538224349231 : n ≤ 300019538224349231 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06616 n (by omega) (by omega)
          else
            if h_300868977253568117 : n ≤ 300868977253568117 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06617 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06618 n (by omega) (by omega)
      else
        if h_304290778938698477 : n ≤ 304290778938698477 then
          if h_302575076145073229 : n ≤ 302575076145073229 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06619 n (by omega) (by omega)
          else
            if h_303431710850136047 : n ≤ 303431710850136047 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06620 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06621 n (by omega) (by omega)
        else
          if h_306016260089416021 : n ≤ 306016260089416021 then
            if h_305152307604695069 : n ≤ 305152307604695069 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06622 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06623 n (by omega) (by omega)
          else
            if h_306882669282213931 : n ≤ 306882669282213931 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06624 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06625 n (by omega) (by omega)
  else
    if h_318371712477729571 : n ≤ 318371712477729571 then
      if h_313016602192835977 : n ≤ 313016602192835977 then
        if h_310372910221627427 : n ≤ 310372910221627427 then
          if h_308622887338201019 : n ≤ 308622887338201019 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06626 n (by omega) (by omega)
          else
            if h_309496671153389219 : n ≤ 309496671153389219 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06627 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06628 n (by omega) (by omega)
        else
          if h_311251636513599853 : n ≤ 311251636513599853 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06629 n (by omega) (by omega)
          else
            if h_312132858702292213 : n ≤ 312132858702292213 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06630 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06631 n (by omega) (by omega)
      else
        if h_315682842703633547 : n ≤ 315682842703633547 then
          if h_313902835363469591 : n ≤ 313902835363469591 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06632 n (by omega) (by omega)
          else
            if h_314791578227261969 : n ≤ 314791578227261969 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06633 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06634 n (by omega) (by omega)
        else
          if h_316576637570507311 : n ≤ 316576637570507311 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06635 n (by omega) (by omega)
          else
            if h_317472853179778609 : n ≤ 317472853179778609 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06636 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06637 n (by omega) (by omega)
    else
      if h_323818492502192819 : n ≤ 323818492502192819 then
        if h_321083550228544637 : n ≤ 321083550228544637 then
          if h_319273116003372649 : n ≤ 319273116003372649 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06638 n (by omega) (by omega)
          else
            if h_320177062391041333 : n ≤ 320177062391041333 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06639 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06640 n (by omega) (by omega)
        else
          if h_321992623492162849 : n ≤ 321992623492162849 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06641 n (by omega) (by omega)
          else
            if h_322904262653063167 : n ≤ 322904262653063167 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06642 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06643 n (by omega) (by omega)
      else
        if h_326576723231288077 : n ≤ 326576723231288077 then
          if h_324735301498578251 : n ≤ 324735301498578251 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06644 n (by omega) (by omega)
          else
            if h_325654727013605831 : n ≤ 325654727013605831 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06645 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06646 n (by omega) (by omega)
        else
          if h_328428568474548397 : n ≤ 328428568474548397 then
            if h_327501360750431767 : n ≤ 327501360750431767 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06647 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06648 n (by omega) (by omega)
          else
            if h_329358404556018727 : n ≤ 329358404556018727 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06649 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06650 n (by omega) (by omega)
