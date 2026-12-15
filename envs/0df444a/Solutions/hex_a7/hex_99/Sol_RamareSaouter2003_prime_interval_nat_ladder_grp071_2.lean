-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp071
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:13:33.489298+00:00
-- url     : https://prove2.me/submissions/750cd6e7-4b56-4bdb-a466-72a7ef6ae729

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_49.hex_a1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03501
import Theorems.hex_77.hex_7b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03502
import Theorems.hex_88.hex_24.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03503
import Theorems.hex_20.hex_e8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03504
import Theorems.hex_43.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03505
import Theorems.hex_69.hex_bc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03506
import Theorems.hex_09.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03507
import Theorems.hex_2f.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03508
import Theorems.hex_1f.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03509
import Theorems.hex_2b.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03510
import Theorems.hex_ca.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03511
import Theorems.hex_a2.hex_6e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03512
import Theorems.hex_12.hex_8f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03513
import Theorems.hex_7d.hex_77.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03514
import Theorems.hex_1e.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03515
import Theorems.hex_51.hex_b3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03516
import Theorems.hex_56.hex_b6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03517
import Theorems.hex_09.hex_36.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03518
import Theorems.hex_a5.hex_1b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03519
import Theorems.hex_e1.hex_a2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03520
import Theorems.hex_48.hex_c8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03521
import Theorems.hex_03.hex_d3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03522
import Theorems.hex_a0.hex_fc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03523
import Theorems.hex_ed.hex_16.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03524
import Theorems.hex_22.hex_f1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03525
import Theorems.hex_8d.hex_fd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03526
import Theorems.hex_d3.hex_60.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03527
import Theorems.hex_d1.hex_27.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03528
import Theorems.hex_27.hex_c7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03529
import Theorems.hex_cb.hex_8e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03530
import Theorems.hex_e4.hex_62.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03531
import Theorems.hex_e0.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03532
import Theorems.hex_b0.hex_b1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03533
import Theorems.hex_b3.hex_88.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03534
import Theorems.hex_fd.hex_2b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03535
import Theorems.hex_45.hex_fb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03536
import Theorems.hex_c5.hex_83.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03537
import Theorems.hex_d0.hex_4f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03538
import Theorems.hex_96.hex_46.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03539
import Theorems.hex_fe.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03540
import Theorems.hex_c0.hex_86.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03541
import Theorems.hex_81.hex_eb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03542
import Theorems.hex_19.hex_f0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03543
import Theorems.hex_78.hex_f5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03544
import Theorems.hex_e4.hex_1a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03545
import Theorems.hex_60.hex_45.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03546
import Theorems.hex_61.hex_81.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03547
import Theorems.hex_2b.hex_b6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03548
import Theorems.hex_41.hex_16.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03549
import Theorems.hex_46.hex_05.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03550

theorem solution (n : Nat)
    (hn : 52218819183697 < n) (hupper : n <= 59087943554933) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_55547300927707 : n ≤ 55547300927707 then
    if h_53790834983671 : n ≤ 53790834983671 then
      if h_52998998912611 : n ≤ 52998998912611 then
        if h_52607462789417 : n ≤ 52607462789417 then
          if h_52348046983723 : n ≤ 52348046983723 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03501 n (by omega) (by omega)
          else
            if h_52477594588577 : n ≤ 52477594588577 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03502 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03503 n (by omega) (by omega)
        else
          if h_52737652379701 : n ≤ 52737652379701 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03504 n (by omega) (by omega)
          else
            if h_52868164155049 : n ≤ 52868164155049 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03505 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03506 n (by omega) (by omega)
      else
        if h_53393449081471 : n ≤ 53393449081471 then
          if h_53130157451747 : n ≤ 53130157451747 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03507 n (by omega) (by omega)
          else
            if h_53261640573523 : n ≤ 53261640573523 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03508 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03509 n (by omega) (by omega)
        else
          if h_53525583780679 : n ≤ 53525583780679 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03510 n (by omega) (by omega)
          else
            if h_53658045478321 : n ≤ 53658045478321 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03511 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03512 n (by omega) (by omega)
    else
      if h_54594501548551 : n ≤ 54594501548551 then
        if h_54191178468649 : n ≤ 54191178468649 then
          if h_53923953107911 : n ≤ 53923953107911 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03513 n (by omega) (by omega)
          else
            if h_54057400664633 : n ≤ 54057400664633 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03514 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03515 n (by omega) (by omega)
        else
          if h_54325287337301 : n ≤ 54325287337301 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03516 n (by omega) (by omega)
          else
            if h_54459728090191 : n ≤ 54459728090191 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03517 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03518 n (by omega) (by omega)
      else
        if h_55000826399917 : n ≤ 55000826399917 then
          if h_54729608535751 : n ≤ 54729608535751 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03519 n (by omega) (by omega)
          else
            if h_54865049877037 : n ≤ 54865049877037 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03520 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03521 n (by omega) (by omega)
        else
          if h_55273388310281 : n ≤ 55273388310281 then
            if h_55136938933729 : n ≤ 55136938933729 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03522 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03523 n (by omega) (by omega)
          else
            if h_55410175363031 : n ≤ 55410175363031 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03524 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03525 n (by omega) (by omega)
  else
    if h_57219518647121 : n ≤ 57219518647121 then
      if h_56377210122763 : n ≤ 56377210122763 then
        if h_55960717080361 : n ≤ 55960717080361 then
          if h_55684765841927 : n ≤ 55684765841927 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03526 n (by omega) (by omega)
          else
            if h_55822570945579 : n ≤ 55822570945579 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03527 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03528 n (by omega) (by omega)
        else
          if h_56099205090541 : n ≤ 56099205090541 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03529 n (by omega) (by omega)
          else
            if h_56238035821999 : n ≤ 56238035821999 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03530 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03531 n (by omega) (by omega)
      else
        if h_56796802954897 : n ≤ 56796802954897 then
          if h_56516728843241 : n ≤ 56516728843241 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03532 n (by omega) (by omega)
          else
            if h_56656592835839 : n ≤ 56656592835839 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03533 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03534 n (by omega) (by omega)
        else
          if h_56937360057001 : n ≤ 56937360057001 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03535 n (by omega) (by omega)
          else
            if h_57078265000769 : n ≤ 57078265000769 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03536 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03537 n (by omega) (by omega)
    else
      if h_58074411753913 : n ≤ 58074411753913 then
        if h_57645380441713 : n ≤ 57645380441713 then
          if h_57361121858993 : n ≤ 57361121858993 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03538 n (by omega) (by omega)
          else
            if h_57503075501453 : n ≤ 57503075501453 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03539 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03540 n (by omega) (by omega)
        else
          if h_57788037549233 : n ≤ 57788037549233 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03541 n (by omega) (by omega)
          else
            if h_57931047695441 : n ≤ 57931047695441 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03542 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03543 n (by omega) (by omega)
      else
        if h_58506636173191 : n ≤ 58506636173191 then
          if h_58218130600711 : n ≤ 58218130600711 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03544 n (by omega) (by omega)
          else
            if h_58362205113733 : n ≤ 58362205113733 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03545 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03546 n (by omega) (by omega)
        else
          if h_58796571462929 : n ≤ 58796571462929 then
            if h_58651424661413 : n ≤ 58651424661413 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03547 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03548 n (by omega) (by omega)
          else
            if h_58942077464401 : n ≤ 58942077464401 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03549 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03550 n (by omega) (by omega)
