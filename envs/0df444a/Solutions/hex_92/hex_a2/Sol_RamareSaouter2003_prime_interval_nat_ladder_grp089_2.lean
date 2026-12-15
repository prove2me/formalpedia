-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp089
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:12:55.415623+00:00
-- url     : https://prove2.me/submissions/0e25761f-f145-4d18-91f5-f3befb149fc9

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_f5.hex_eb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04401
import Theorems.hex_28.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04402
import Theorems.hex_a5.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04403
import Theorems.hex_a9.hex_e9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04404
import Theorems.hex_58.hex_42.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04405
import Theorems.hex_77.hex_ab.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04406
import Theorems.hex_8e.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04407
import Theorems.hex_99.hex_09.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04408
import Theorems.hex_46.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04409
import Theorems.hex_5c.hex_4c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04410
import Theorems.hex_71.hex_92.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04411
import Theorems.hex_04.hex_05.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04412
import Theorems.hex_66.hex_8e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04413
import Theorems.hex_9b.hex_93.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04414
import Theorems.hex_7a.hex_3a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04415
import Theorems.hex_2a.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04416
import Theorems.hex_c3.hex_b9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04417
import Theorems.hex_b3.hex_72.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04418
import Theorems.hex_19.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04419
import Theorems.hex_47.hex_ff.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04420
import Theorems.hex_83.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04421
import Theorems.hex_bb.hex_16.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04422
import Theorems.hex_68.hex_0c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04423
import Theorems.hex_6e.hex_3b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04424
import Theorems.hex_07.hex_4d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04425
import Theorems.hex_08.hex_1a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04426
import Theorems.hex_d9.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04427
import Theorems.hex_73.hex_24.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04428
import Theorems.hex_61.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04429
import Theorems.hex_08.hex_86.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04430
import Theorems.hex_84.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04431
import Theorems.hex_72.hex_ac.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04432
import Theorems.hex_0c.hex_52.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04433
import Theorems.hex_4a.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04434
import Theorems.hex_b3.hex_36.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04435
import Theorems.hex_17.hex_8e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04436
import Theorems.hex_9d.hex_db.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04437
import Theorems.hex_48.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04438
import Theorems.hex_2e.hex_86.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04439
import Theorems.hex_aa.hex_d1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04440
import Theorems.hex_8a.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04441
import Theorems.hex_f3.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04442
import Theorems.hex_bc.hex_2a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04443
import Theorems.hex_ac.hex_ca.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04444
import Theorems.hex_f4.hex_c3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04445
import Theorems.hex_bf.hex_15.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04446
import Theorems.hex_60.hex_f8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04447
import Theorems.hex_5f.hex_e9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04448
import Theorems.hex_6d.hex_43.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04449
import Theorems.hex_7a.hex_5d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04450

theorem solution (n : Nat)
    (hn : 570899461905341 < n) (hupper : n <= 657550128634237) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_612701177486971 : n ≤ 612701177486971 then
    if h_590592912236989 : n ≤ 590592912236989 then
      if h_580663793845279 : n ≤ 580663793845279 then
        if h_575760144620849 : n ≤ 575760144620849 then
          if h_572514751605361 : n ≤ 572514751605361 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04401 n (by omega) (by omega)
          else
            if h_574134960010561 : n ≤ 574134960010561 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04402 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04403 n (by omega) (by omega)
        else
          if h_577390125407443 : n ≤ 577390125407443 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04404 n (by omega) (by omega)
          else
            if h_579024671584939 : n ≤ 579024671584939 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04405 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04406 n (by omega) (by omega)
      else
        if h_585607836251531 : n ≤ 585607836251531 then
          if h_582307548335657 : n ≤ 582307548335657 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04407 n (by omega) (by omega)
          else
            if h_583955318726729 : n ≤ 583955318726729 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04408 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04409 n (by omega) (by omega)
        else
          if h_587263028068273 : n ≤ 587263028068273 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04410 n (by omega) (by omega)
          else
            if h_588925605188407 : n ≤ 588925605188407 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04411 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04412 n (by omega) (by omega)
    else
      if h_600695513896403 : n ≤ 600695513896403 then
        if h_595622496697693 : n ≤ 595622496697693 then
          if h_592264960125017 : n ≤ 592264960125017 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04413 n (by omega) (by omega)
          else
            if h_593941763219797 : n ≤ 593941763219797 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04414 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04415 n (by omega) (by omega)
        else
          if h_597308830651651 : n ≤ 597308830651651 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04416 n (by omega) (by omega)
          else
            if h_598999703296843 : n ≤ 598999703296843 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04417 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04418 n (by omega) (by omega)
      else
        if h_605811702371731 : n ≤ 605811702371731 then
          if h_602396125516517 : n ≤ 602396125516517 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04419 n (by omega) (by omega)
          else
            if h_604101454121861 : n ≤ 604101454121861 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04420 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04421 n (by omega) (by omega)
        else
          if h_609246557566597 : n ≤ 609246557566597 then
            if h_607526832469057 : n ≤ 607526832469057 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04422 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04423 n (by omega) (by omega)
          else
            if h_610971486053119 : n ≤ 610971486053119 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04424 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04425 n (by omega) (by omega)
  else
    if h_633832353266599 : n ≤ 633832353266599 then
      if h_623178596948933 : n ≤ 623178596948933 then
        if h_617917945673153 : n ≤ 617917945673153 then
          if h_614434750756367 : n ≤ 614434750756367 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04426 n (by omega) (by omega)
          else
            if h_616174397349583 : n ≤ 616174397349583 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04427 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04428 n (by omega) (by omega)
        else
          if h_619665947812237 : n ≤ 619665947812237 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04429 n (by omega) (by omega)
          else
            if h_621419810529173 : n ≤ 621419810529173 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04430 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04431 n (by omega) (by omega)
      else
        if h_628483307968277 : n ≤ 628483307968277 then
          if h_624942218587217 : n ≤ 624942218587217 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04432 n (by omega) (by omega)
          else
            if h_626709333929741 : n ≤ 626709333929741 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04433 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04434 n (by omega) (by omega)
        else
          if h_630261142357229 : n ≤ 630261142357229 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04435 n (by omega) (by omega)
          else
            if h_632042996768903 : n ≤ 632042996768903 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04436 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04437 n (by omega) (by omega)
    else
      if h_644670802715053 : n ≤ 644670802715053 then
        if h_639229701594929 : n ≤ 639229701594929 then
          if h_635625698952857 : n ≤ 635625698952857 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04438 n (by omega) (by omega)
          else
            if h_637425315172861 : n ≤ 637425315172861 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04439 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04440 n (by omega) (by omega)
        else
          if h_641038763789693 : n ≤ 641038763789693 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04441 n (by omega) (by omega)
          else
            if h_642852055115189 : n ≤ 642852055115189 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04442 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04443 n (by omega) (by omega)
      else
        if h_650158166365787 : n ≤ 650158166365787 then
          if h_646492830892547 : n ≤ 646492830892547 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04444 n (by omega) (by omega)
          else
            if h_648322829735407 : n ≤ 648322829735407 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04445 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04446 n (by omega) (by omega)
        else
          if h_653843735076703 : n ≤ 653843735076703 then
            if h_651997938026257 : n ≤ 651997938026257 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04447 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04448 n (by omega) (by omega)
          else
            if h_655694034722147 : n ≤ 655694034722147 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04449 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04450 n (by omega) (by omega)
