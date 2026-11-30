-- Prove2me | solution 1 for RamareSaouter2003.prime_interval_nat_ladder_grp072
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-10-12T05:39:04.159694+00:00
-- url     : https://prove2.me/submissions/bea16dad-4760-46cf-b1a0-bcf0ea7cc0cd

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_52.hex_30.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03551
import Theorems.hex_fc.hex_ce.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03552
import Theorems.hex_f0.hex_62.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03553
import Theorems.hex_2c.hex_22.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03554
import Theorems.hex_c3.hex_c8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03555
import Theorems.hex_6c.hex_eb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03556
import Theorems.hex_08.hex_cd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03557
import Theorems.hex_38.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03558
import Theorems.hex_11.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03559
import Theorems.hex_f9.hex_bf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03560
import Theorems.hex_10.hex_32.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03561
import Theorems.hex_e9.hex_f3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03562
import Theorems.hex_bf.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03563
import Theorems.hex_f1.hex_be.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03564
import Theorems.hex_a0.hex_d2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03565
import Theorems.hex_cb.hex_15.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03566
import Theorems.hex_6f.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03567
import Theorems.hex_26.hex_cc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03568
import Theorems.hex_40.hex_c7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03569
import Theorems.hex_68.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03570
import Theorems.hex_db.hex_4a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03571
import Theorems.hex_40.hex_48.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03572
import Theorems.hex_c9.hex_c5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03573
import Theorems.hex_bd.hex_4d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03574
import Theorems.hex_bc.hex_fe.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03575
import Theorems.hex_8a.hex_e9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03576
import Theorems.hex_1b.hex_ac.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03577
import Theorems.hex_1c.hex_5c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03578
import Theorems.hex_1b.hex_f5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03579
import Theorems.hex_c9.hex_7b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03580
import Theorems.hex_b3.hex_e7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03581
import Theorems.hex_74.hex_8b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03582
import Theorems.hex_45.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03583
import Theorems.hex_99.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03584
import Theorems.hex_69.hex_32.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03585
import Theorems.hex_45.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03586
import Theorems.hex_c3.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03587
import Theorems.hex_84.hex_98.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03588
import Theorems.hex_54.hex_0a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03589
import Theorems.hex_21.hex_c4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03590
import Theorems.hex_0c.hex_37.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03591
import Theorems.hex_97.hex_b0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03592
import Theorems.hex_d8.hex_a1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03593
import Theorems.hex_c0.hex_ca.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03594
import Theorems.hex_0c.hex_45.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03595
import Theorems.hex_62.hex_7b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03596
import Theorems.hex_d9.hex_30.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03597
import Theorems.hex_fd.hex_bc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03598
import Theorems.hex_94.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03599
import Theorems.hex_b9.hex_72.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03600

theorem solution (n : Nat)
    (hn : 59087943554933 < n) (hupper : n <= 66860666865847) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  rcases Nat.lt_or_ge 62854270418521 n with h2 | h2
  · -- n > 62854270418521
    rcases Nat.lt_or_ge 64746460011061 n with h4 | h4
    · -- n > 64746460011061
      rcases Nat.lt_or_ge 65713810028327 n with h6 | h6
      · -- n > 65713810028327
        rcases Nat.lt_or_ge 66202891406887 n with h8 | h8
        · -- n > 66202891406887
          rcases Nat.lt_or_ge 66530966233031 n with h10 | h10
          · -- n > 66530966233031
            rcases Nat.lt_or_ge 66695612820983 n with h12 | h12
            · -- n > 66695612820983
              exact RamareSaouter2003.prime_interval_nat_ladder_c03600 n (by omega) (by omega)
            · -- n <= 66695612820983
              exact RamareSaouter2003.prime_interval_nat_ladder_c03599 n (by omega) (by omega)
          · -- n <= 66530966233031
            rcases Nat.lt_or_ge 66366726096217 n with h12 | h12
            · -- n > 66366726096217
              exact RamareSaouter2003.prime_interval_nat_ladder_c03598 n (by omega) (by omega)
            · -- n <= 66366726096217
              exact RamareSaouter2003.prime_interval_nat_ladder_c03597 n (by omega) (by omega)
        · -- n <= 66202891406887
          rcases Nat.lt_or_ge 65876434370287 n with h10 | h10
          · -- n > 65876434370287
            rcases Nat.lt_or_ge 66039461164507 n with h12 | h12
            · -- n > 66039461164507
              exact RamareSaouter2003.prime_interval_nat_ladder_c03596 n (by omega) (by omega)
            · -- n <= 66039461164507
              exact RamareSaouter2003.prime_interval_nat_ladder_c03595 n (by omega) (by omega)
          · -- n <= 65876434370287
            exact RamareSaouter2003.prime_interval_nat_ladder_c03594 n (by omega) (by omega)
      · -- n <= 65713810028327
        rcases Nat.lt_or_ge 65228341793803 n with h8 | h8
        · -- n > 65228341793803
          rcases Nat.lt_or_ge 65389764729973 n with h10 | h10
          · -- n > 65389764729973
            rcases Nat.lt_or_ge 65551587145171 n with h12 | h12
            · -- n > 65551587145171
              exact RamareSaouter2003.prime_interval_nat_ladder_c03593 n (by omega) (by omega)
            · -- n <= 65551587145171
              exact RamareSaouter2003.prime_interval_nat_ladder_c03592 n (by omega) (by omega)
          · -- n <= 65389764729973
            exact RamareSaouter2003.prime_interval_nat_ladder_c03591 n (by omega) (by omega)
        · -- n <= 65228341793803
          rcases Nat.lt_or_ge 64906690416899 n with h10 | h10
          · -- n > 64906690416899
            rcases Nat.lt_or_ge 65067317350697 n with h12 | h12
            · -- n > 65067317350697
              exact RamareSaouter2003.prime_interval_nat_ladder_c03590 n (by omega) (by omega)
            · -- n <= 65067317350697
              exact RamareSaouter2003.prime_interval_nat_ladder_c03589 n (by omega) (by omega)
          · -- n <= 64906690416899
            exact RamareSaouter2003.prime_interval_nat_ladder_c03588 n (by omega) (by omega)
    · -- n <= 64746460011061
      rcases Nat.lt_or_ge 63793350015377 n with h6 | h6
      · -- n > 63793350015377
        rcases Nat.lt_or_ge 64268138184829 n with h8 | h8
        · -- n > 64268138184829
          rcases Nat.lt_or_ge 64427184870203 n with h10 | h10
          · -- n > 64427184870203
            rcases Nat.lt_or_ge 64586625154349 n with h12 | h12
            · -- n > 64586625154349
              exact RamareSaouter2003.prime_interval_nat_ladder_c03587 n (by omega) (by omega)
            · -- n <= 64586625154349
              exact RamareSaouter2003.prime_interval_nat_ladder_c03586 n (by omega) (by omega)
          · -- n <= 64427184870203
            exact RamareSaouter2003.prime_interval_nat_ladder_c03585 n (by omega) (by omega)
        · -- n <= 64268138184829
          rcases Nat.lt_or_ge 63951221725481 n with h10 | h10
          · -- n > 63951221725481
            rcases Nat.lt_or_ge 64109484126409 n with h12 | h12
            · -- n > 64109484126409
              exact RamareSaouter2003.prime_interval_nat_ladder_c03584 n (by omega) (by omega)
            · -- n <= 64109484126409
              exact RamareSaouter2003.prime_interval_nat_ladder_c03583 n (by omega) (by omega)
          · -- n <= 63951221725481
            exact RamareSaouter2003.prime_interval_nat_ladder_c03582 n (by omega) (by omega)
      · -- n <= 63793350015377
        rcases Nat.lt_or_ge 63322069397201 n with h8 | h8
        · -- n > 63322069397201
          rcases Nat.lt_or_ge 63478774812097 n with h10 | h10
          · -- n > 63478774812097
            rcases Nat.lt_or_ge 63635868031607 n with h12 | h12
            · -- n > 63635868031607
              exact RamareSaouter2003.prime_interval_nat_ladder_c03581 n (by omega) (by omega)
            · -- n <= 63635868031607
              exact RamareSaouter2003.prime_interval_nat_ladder_c03580 n (by omega) (by omega)
          · -- n <= 63478774812097
            exact RamareSaouter2003.prime_interval_nat_ladder_c03579 n (by omega) (by omega)
        · -- n <= 63322069397201
          rcases Nat.lt_or_ge 63009818154097 n with h10 | h10
          · -- n > 63009818154097
            rcases Nat.lt_or_ge 63165750829453 n with h12 | h12
            · -- n > 63165750829453
              exact RamareSaouter2003.prime_interval_nat_ladder_c03578 n (by omega) (by omega)
            · -- n <= 63165750829453
              exact RamareSaouter2003.prime_interval_nat_ladder_c03577 n (by omega) (by omega)
          · -- n <= 63009818154097
            exact RamareSaouter2003.prime_interval_nat_ladder_c03576 n (by omega) (by omega)
  · -- n <= 62854270418521
    rcases Nat.lt_or_ge 60866750167681 n with h4 | h4
    · -- n > 60866750167681
      rcases Nat.lt_or_ge 61776135048581 n with h6 | h6
      · -- n > 61776135048581
        rcases Nat.lt_or_ge 62235909901003 n with h8 | h8
        · -- n > 62235909901003
          rcases Nat.lt_or_ge 62544325966961 n with h10 | h10
          · -- n > 62544325966961
            rcases Nat.lt_or_ge 62699106672121 n with h12 | h12
            · -- n > 62699106672121
              exact RamareSaouter2003.prime_interval_nat_ladder_c03575 n (by omega) (by omega)
            · -- n <= 62699106672121
              exact RamareSaouter2003.prime_interval_nat_ladder_c03574 n (by omega) (by omega)
          · -- n <= 62544325966961
            rcases Nat.lt_or_ge 62389927357741 n with h12 | h12
            · -- n > 62389927357741
              exact RamareSaouter2003.prime_interval_nat_ladder_c03573 n (by omega) (by omega)
            · -- n <= 62389927357741
              exact RamareSaouter2003.prime_interval_nat_ladder_c03572 n (by omega) (by omega)
        · -- n <= 62235909901003
          rcases Nat.lt_or_ge 61929014683841 n with h10 | h10
          · -- n > 61929014683841
            rcases Nat.lt_or_ge 62082272655911 n with h12 | h12
            · -- n > 62082272655911
              exact RamareSaouter2003.prime_interval_nat_ladder_c03571 n (by omega) (by omega)
            · -- n <= 62082272655911
              exact RamareSaouter2003.prime_interval_nat_ladder_c03570 n (by omega) (by omega)
          · -- n <= 61929014683841
            exact RamareSaouter2003.prime_interval_nat_ladder_c03569 n (by omega) (by omega)
      · -- n <= 61776135048581
        rcases Nat.lt_or_ge 61319756835331 n with h8 | h8
        · -- n > 61319756835331
          rcases Nat.lt_or_ge 61471507054987 n with h10 | h10
          · -- n > 61471507054987
            rcases Nat.lt_or_ge 61623632816201 n with h12 | h12
            · -- n > 61623632816201
              exact RamareSaouter2003.prime_interval_nat_ladder_c03568 n (by omega) (by omega)
            · -- n <= 61623632816201
              exact RamareSaouter2003.prime_interval_nat_ladder_c03567 n (by omega) (by omega)
          · -- n <= 61471507054987
            exact RamareSaouter2003.prime_interval_nat_ladder_c03566 n (by omega) (by omega)
        · -- n <= 61319756835331
          rcases Nat.lt_or_ge 61017379315331 n with h10 | h10
          · -- n > 61017379315331
            rcases Nat.lt_or_ge 61168381230403 n with h12 | h12
            · -- n > 61168381230403
              exact RamareSaouter2003.prime_interval_nat_ladder_c03565 n (by omega) (by omega)
            · -- n <= 61168381230403
              exact RamareSaouter2003.prime_interval_nat_ladder_c03564 n (by omega) (by omega)
          · -- n <= 61017379315331
            exact RamareSaouter2003.prime_interval_nat_ladder_c03563 n (by omega) (by omega)
    · -- n <= 60866750167681
      rcases Nat.lt_or_ge 59970752023639 n with h6 | h6
      · -- n > 59970752023639
        rcases Nat.lt_or_ge 60417090138463 n with h8 | h8
        · -- n > 60417090138463
          rcases Nat.lt_or_ge 60566606495957 n with h10 | h10
          · -- n > 60566606495957
            rcases Nat.lt_or_ge 60716492867221 n with h12 | h12
            · -- n > 60716492867221
              exact RamareSaouter2003.prime_interval_nat_ladder_c03562 n (by omega) (by omega)
            · -- n <= 60716492867221
              exact RamareSaouter2003.prime_interval_nat_ladder_c03561 n (by omega) (by omega)
          · -- n <= 60566606495957
            exact RamareSaouter2003.prime_interval_nat_ladder_c03560 n (by omega) (by omega)
        · -- n <= 60417090138463
          rcases Nat.lt_or_ge 60119163812219 n with h10 | h10
          · -- n > 60119163812219
            rcases Nat.lt_or_ge 60267942880861 n with h12 | h12
            · -- n > 60267942880861
              exact RamareSaouter2003.prime_interval_nat_ladder_c03559 n (by omega) (by omega)
            · -- n <= 60267942880861
              exact RamareSaouter2003.prime_interval_nat_ladder_c03558 n (by omega) (by omega)
          · -- n <= 60119163812219
            exact RamareSaouter2003.prime_interval_nat_ladder_c03557 n (by omega) (by omega)
      · -- n <= 59970752023639
        rcases Nat.lt_or_ge 59527711282321 n with h8 | h8
        · -- n > 59527711282321
          rcases Nat.lt_or_ge 59675026662019 n with h10 | h10
          · -- n > 59675026662019
            rcases Nat.lt_or_ge 59822706608369 n with h12 | h12
            · -- n > 59822706608369
              exact RamareSaouter2003.prime_interval_nat_ladder_c03556 n (by omega) (by omega)
            · -- n <= 59822706608369
              exact RamareSaouter2003.prime_interval_nat_ladder_c03555 n (by omega) (by omega)
          · -- n <= 59675026662019
            exact RamareSaouter2003.prime_interval_nat_ladder_c03554 n (by omega) (by omega)
        · -- n <= 59527711282321
          rcases Nat.lt_or_ge 59234170625489 n with h10 | h10
          · -- n > 59234170625489
            rcases Nat.lt_or_ge 59380759569431 n with h12 | h12
            · -- n > 59380759569431
              exact RamareSaouter2003.prime_interval_nat_ladder_c03553 n (by omega) (by omega)
            · -- n <= 59380759569431
              exact RamareSaouter2003.prime_interval_nat_ladder_c03552 n (by omega) (by omega)
          · -- n <= 59234170625489
            exact RamareSaouter2003.prime_interval_nat_ladder_c03551 n (by omega) (by omega)
