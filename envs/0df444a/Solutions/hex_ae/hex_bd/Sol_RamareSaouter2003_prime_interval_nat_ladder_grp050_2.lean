-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp050
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:08.372022+00:00
-- url     : https://prove2.me/submissions/36bf0050-9e3a-4110-85ee-408b6e041b44

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_7f.hex_d8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02451
import Theorems.hex_37.hex_89.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02452
import Theorems.hex_6a.hex_b7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02453
import Theorems.hex_ec.hex_dd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02454
import Theorems.hex_29.hex_46.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02455
import Theorems.hex_f8.hex_97.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02456
import Theorems.hex_62.hex_fd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02457
import Theorems.hex_c4.hex_31.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02458
import Theorems.hex_2d.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02459
import Theorems.hex_01.hex_fd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02460
import Theorems.hex_e0.hex_7b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02461
import Theorems.hex_2d.hex_fb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02462
import Theorems.hex_74.hex_06.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02463
import Theorems.hex_d6.hex_3c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02464
import Theorems.hex_55.hex_53.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02465
import Theorems.hex_e3.hex_7b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02466
import Theorems.hex_86.hex_bb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02467
import Theorems.hex_54.hex_a9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02468
import Theorems.hex_95.hex_99.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02469
import Theorems.hex_56.hex_97.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02470
import Theorems.hex_c3.hex_6e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02471
import Theorems.hex_11.hex_e1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02472
import Theorems.hex_e2.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02473
import Theorems.hex_79.hex_97.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02474
import Theorems.hex_5b.hex_a9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02475
import Theorems.hex_1b.hex_d8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02476
import Theorems.hex_03.hex_a4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02477
import Theorems.hex_ee.hex_89.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02478
import Theorems.hex_f1.hex_dd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02479
import Theorems.hex_e9.hex_71.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02480
import Theorems.hex_2d.hex_fd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02481
import Theorems.hex_c9.hex_2a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02482
import Theorems.hex_70.hex_04.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02483
import Theorems.hex_b9.hex_e8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02484
import Theorems.hex_41.hex_37.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02485
import Theorems.hex_ce.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02486
import Theorems.hex_89.hex_e5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02487
import Theorems.hex_1f.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02488
import Theorems.hex_9f.hex_cf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02489
import Theorems.hex_94.hex_4e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02490
import Theorems.hex_19.hex_ec.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02491
import Theorems.hex_06.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02492
import Theorems.hex_59.hex_ea.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02493
import Theorems.hex_7e.hex_b4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02494
import Theorems.hex_c2.hex_ef.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02495
import Theorems.hex_4a.hex_80.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02496
import Theorems.hex_cd.hex_ac.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02497
import Theorems.hex_93.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02498
import Theorems.hex_4b.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02499
import Theorems.hex_b5.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02500

theorem solution (n : Nat)
    (hn : 3896894525047 < n) (hupper : n <= 4409511496801) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_4145286626189 : n ≤ 4145286626189 then
    if h_4014208164859 : n ≤ 4014208164859 then
      if h_3955116410473 : n ≤ 3955116410473 then
        if h_3925897538917 : n ≤ 3925897538917 then
          if h_3906538310821 : n ≤ 3906538310821 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02451 n (by omega) (by omega)
          else
            if h_3916205962439 : n ≤ 3916205962439 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02452 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02453 n (by omega) (by omega)
        else
          if h_3935613099511 : n ≤ 3935613099511 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02454 n (by omega) (by omega)
          else
            if h_3945352703563 : n ≤ 3945352703563 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02455 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02456 n (by omega) (by omega)
      else
        if h_3984552746287 : n ≤ 3984552746287 then
          if h_3964904280059 : n ≤ 3964904280059 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02457 n (by omega) (by omega)
          else
            if h_3974716371973 : n ≤ 3974716371973 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02458 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02459 n (by omega) (by omega)
        else
          if h_3994413462967 : n ≤ 3994413462967 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02460 n (by omega) (by omega)
          else
            if h_4004298582377 : n ≤ 4004298582377 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02461 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02462 n (by omega) (by omega)
    else
      if h_4074182784601 : n ≤ 4074182784601 then
        if h_4044084296677 : n ≤ 4044084296677 then
          if h_4024142270963 : n ≤ 4024142270963 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02463 n (by omega) (by omega)
          else
            if h_4034100961183 : n ≤ 4034100961183 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02464 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02465 n (by omega) (by omega)
        else
          if h_4054092338299 : n ≤ 4054092338299 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02466 n (by omega) (by omega)
          else
            if h_4064125147157 : n ≤ 4064125147157 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02467 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02468 n (by omega) (by omega)
      else
        if h_4104505283479 : n ≤ 4104505283479 then
          if h_4084265312051 : n ≤ 4084265312051 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02469 n (by omega) (by omega)
          else
            if h_4094372791109 : n ≤ 4094372791109 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02470 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02471 n (by omega) (by omega)
        else
          if h_4124845555703 : n ≤ 4124845555703 then
            if h_4114662851099 : n ≤ 4114662851099 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02472 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02473 n (by omega) (by omega)
          else
            if h_4135053459983 : n ≤ 4135053459983 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02474 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02475 n (by omega) (by omega)
  else
    if h_4270077958969 : n ≤ 4270077958969 then
      if h_4207219634993 : n ≤ 4207219634993 then
        if h_4176138322243 : n ≤ 4176138322243 then
          if h_4155545116883 : n ≤ 4155545116883 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02476 n (by omega) (by omega)
          else
            if h_4165828994629 : n ≤ 4165828994629 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02477 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02478 n (by omega) (by omega)
        else
          if h_4186473162743 : n ≤ 4186473162743 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02479 n (by omega) (by omega)
          else
            if h_4196833579193 : n ≤ 4196833579193 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02480 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02481 n (by omega) (by omega)
      else
        if h_4238532273389 : n ≤ 4238532273389 then
          if h_4217631393553 : n ≤ 4217631393553 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02482 n (by omega) (by omega)
          else
            if h_4228068918401 : n ≤ 4228068918401 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02483 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02484 n (by omega) (by omega)
        else
          if h_4249021522363 : n ≤ 4249021522363 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02485 n (by omega) (by omega)
          else
            if h_4259536729457 : n ≤ 4259536729457 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02486 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02487 n (by omega) (by omega)
    else
      if h_4333875423043 : n ≤ 4333875423043 then
        if h_4301858426573 : n ≤ 4301858426573 then
          if h_4280645275237 : n ≤ 4280645275237 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02488 n (by omega) (by omega)
          else
            if h_4291238742881 : n ≤ 4291238742881 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02489 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02490 n (by omega) (by omega)
        else
          if h_4312504391093 : n ≤ 4312504391093 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02491 n (by omega) (by omega)
          else
            if h_4323176701589 : n ≤ 4323176701589 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02492 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02493 n (by omega) (by omega)
      else
        if h_4366130709401 : n ≤ 4366130709401 then
          if h_4344600621241 : n ≤ 4344600621241 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02494 n (by omega) (by omega)
          else
            if h_4355352361447 : n ≤ 4355352361447 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02495 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02496 n (by omega) (by omega)
        else
          if h_4387767491531 : n ≤ 4387767491531 then
            if h_4376935730413 : n ≤ 4376935730413 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02497 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02498 n (by omega) (by omega)
          else
            if h_4398626058109 : n ≤ 4398626058109 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02499 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02500 n (by omega) (by omega)
