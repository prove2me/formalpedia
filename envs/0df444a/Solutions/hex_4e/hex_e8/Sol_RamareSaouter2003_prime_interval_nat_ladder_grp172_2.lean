-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp172
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:47.491855+00:00
-- url     : https://prove2.me/submissions/3b88fd7e-ff2d-46ca-838b-2a5ebfbbd4b2

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_a5.hex_a2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08522
import Theorems.hex_26.hex_b6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08523
import Theorems.hex_77.hex_6b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08524
import Theorems.hex_5a.hex_45.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08525
import Theorems.hex_18.hex_39.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08526
import Theorems.hex_97.hex_b2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08527
import Theorems.hex_71.hex_3d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08528
import Theorems.hex_ae.hex_86.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08529
import Theorems.hex_37.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08530
import Theorems.hex_72.hex_69.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08531
import Theorems.hex_33.hex_9f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08532
import Theorems.hex_c8.hex_0b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08533
import Theorems.hex_ab.hex_61.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08534
import Theorems.hex_ba.hex_69.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08535
import Theorems.hex_ec.hex_25.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08536
import Theorems.hex_c4.hex_a3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08537
import Theorems.hex_1e.hex_d1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08538
import Theorems.hex_c3.hex_20.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08539
import Theorems.hex_75.hex_32.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08540
import Theorems.hex_7c.hex_6b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08541
import Theorems.hex_a6.hex_4f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08542
import Theorems.hex_bd.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08543
import Theorems.hex_d7.hex_d0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08544
import Theorems.hex_82.hex_89.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08545
import Theorems.hex_97.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08546
import Theorems.hex_dd.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08547
import Theorems.hex_72.hex_f5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08548
import Theorems.hex_4d.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08549
import Theorems.hex_32.hex_25.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08550
import Theorems.hex_87.hex_7b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08551
import Theorems.hex_02.hex_6f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08552
import Theorems.hex_ab.hex_99.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08553
import Theorems.hex_1c.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08554
import Theorems.hex_fc.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08555
import Theorems.hex_c4.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08556
import Theorems.hex_b5.hex_95.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08557
import Theorems.hex_3e.hex_a1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08558
import Theorems.hex_2c.hex_90.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08559
import Theorems.hex_bb.hex_af.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08560
import Theorems.hex_e6.hex_de.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08561
import Theorems.hex_43.hex_5d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08562
import Theorems.hex_7e.hex_3e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08563
import Theorems.hex_85.hex_ec.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08564
import Theorems.hex_ee.hex_6a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08565
import Theorems.hex_15.hex_6a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08566
import Theorems.hex_0d.hex_d8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08567
import Theorems.hex_67.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08568
import Theorems.hex_3d.hex_fc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08569
import Theorems.hex_ad.hex_ac.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08570

theorem solution (n : Nat)
    (hn : 55110872013924363761 < n) (hupper : n <= 62115373307991419869) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_58437008053202423153 : n ≤ 58437008053202423153 then
    if h_56749576813895141851 : n ≤ 56749576813895141851 then
      if h_55924222458725995643 : n ≤ 55924222458725995643 then
        if h_55516057608694598737 : n ≤ 55516057608694598737 then
          if h_55245603769223516503 : n ≤ 55245603769223516503 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08522 n (by omega) (by omega)
          else
            if h_55380665566384808261 : n ≤ 55380665566384808261 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08523 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08524 n (by omega) (by omega)
        else
          if h_55651780515691174459 : n ≤ 55651780515691174459 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08525 n (by omega) (by omega)
          else
            if h_55787835238363658741 : n ≤ 55787835238363658741 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08526 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08527 n (by omega) (by omega)
      else
        if h_56335388127513964669 : n ≤ 56335388127513964669 then
          if h_56060943130519077299 : n ≤ 56060943130519077299 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08528 n (by omega) (by omega)
          else
            if h_56197998314599890179 : n ≤ 56197998314599890179 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08529 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08530 n (by omega) (by omega)
        else
          if h_56473114132194391913 : n ≤ 56473114132194391913 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08531 n (by omega) (by omega)
          else
            if h_56611176550157079013 : n ≤ 56611176550157079013 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08532 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08533 n (by omega) (by omega)
    else
      if h_57587111156558068187 : n ≤ 57587111156558068187 then
        if h_57166810643405736563 : n ≤ 57166810643405736563 then
          if h_56888315419846578601 : n ≤ 56888315419846578601 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08534 n (by omega) (by omega)
          else
            if h_57027393156345335161 : n ≤ 57027393156345335161 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08535 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08536 n (by omega) (by omega)
        else
          if h_57306569275480855621 : n ≤ 57306569275480855621 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08537 n (by omega) (by omega)
          else
            if h_57446669010969976363 : n ≤ 57446669010969976363 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08538 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08539 n (by omega) (by omega)
      else
        if h_58010503152120180853 : n ≤ 58010503152120180853 then
          if h_57727897390973868983 : n ≤ 57727897390973868983 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08540 n (by omega) (by omega)
          else
            if h_57869027749221938033 : n ≤ 57869027749221938033 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08541 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08542 n (by omega) (by omega)
        else
          if h_58152324399777786667 : n ≤ 58152324399777786667 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08543 n (by omega) (by omega)
          else
            if h_58294492386829128797 : n ≤ 58294492386829128797 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08544 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08545 n (by omega) (by omega)
  else
    if h_60174613313063934577 : n ≤ 60174613313063934577 then
      if h_59299446657039627053 : n ≤ 59299446657039627053 then
        if h_58866647413757834653 : n ≤ 58866647413757834653 then
          if h_58579872036438698893 : n ≤ 58579872036438698893 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08546 n (by omega) (by omega)
          else
            if h_58723084283731609253 : n ≤ 58723084283731609253 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08547 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08548 n (by omega) (by omega)
        else
          if h_59010561653468942287 : n ≤ 59010561653468942287 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08549 n (by omega) (by omega)
          else
            if h_59154827848230417829 : n ≤ 59154827848230417829 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08550 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08551 n (by omega) (by omega)
      else
        if h_59735427230725522519 : n ≤ 59735427230725522519 then
          if h_59444418402743146777 : n ≤ 59444418402743146777 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08552 n (by omega) (by omega)
          else
            if h_59589745259892280157 : n ≤ 59589745259892280157 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08553 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08554 n (by omega) (by omega)
        else
          if h_59881465616162439629 : n ≤ 59881465616162439629 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08555 n (by omega) (by omega)
          else
            if h_60027860076957017243 : n ≤ 60027860076957017243 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08556 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08557 n (by omega) (by omega)
    else
      if h_61062695850637498363 : n ≤ 61062695850637498363 then
        if h_60617027732976324601 : n ≤ 60617027732976324601 then
          if h_60321723900589244773 : n ≤ 60321723900589244773 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08558 n (by omega) (by omega)
          else
            if h_60469195636317813977 : n ≤ 60469195636317813977 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08559 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08560 n (by omega) (by omega)
        else
          if h_60765221397901290979 : n ≤ 60765221397901290979 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08561 n (by omega) (by omega)
          else
            if h_60913777185172041913 : n ≤ 60913777185172041913 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08562 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08563 n (by omega) (by omega)
      else
        if h_61511641038264038591 : n ≤ 61511641038264038591 then
          if h_61211979092422996921 : n ≤ 61211979092422996921 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08564 n (by omega) (by omega)
          else
            if h_61361627124256483523 : n ≤ 61361627124256483523 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08565 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08566 n (by omega) (by omega)
        else
          if h_61812770078083805161 : n ≤ 61812770078083805161 then
            if h_61662021788340306803 : n ≤ 61662021788340306803 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08567 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08568 n (by omega) (by omega)
          else
            if h_61963887004652987401 : n ≤ 61963887004652987401 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08569 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08570 n (by omega) (by omega)
