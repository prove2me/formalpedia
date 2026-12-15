-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp175
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:47.350452+00:00
-- url     : https://prove2.me/submissions/fee282f6-5472-422f-ac24-2298006a952c

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_0e.hex_0e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08669
import Theorems.hex_6b.hex_3b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08670
import Theorems.hex_9c.hex_2f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08671
import Theorems.hex_85.hex_de.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08672
import Theorems.hex_1d.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08673
import Theorems.hex_bd.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08674
import Theorems.hex_6c.hex_fe.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08675
import Theorems.hex_86.hex_98.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08676
import Theorems.hex_c0.hex_dd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08677
import Theorems.hex_ea.hex_1e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08678
import Theorems.hex_c8.hex_2a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08679
import Theorems.hex_c9.hex_e1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08680
import Theorems.hex_9c.hex_7b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08681
import Theorems.hex_85.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08682
import Theorems.hex_47.hex_13.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08683
import Theorems.hex_4e.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08684
import Theorems.hex_be.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08685
import Theorems.hex_94.hex_da.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08686
import Theorems.hex_af.hex_89.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08687
import Theorems.hex_2b.hex_42.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08688
import Theorems.hex_f3.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08689
import Theorems.hex_80.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08690
import Theorems.hex_5b.hex_38.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08691
import Theorems.hex_8d.hex_6f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08692
import Theorems.hex_70.hex_3a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08693
import Theorems.hex_21.hex_de.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08694
import Theorems.hex_9c.hex_94.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08695
import Theorems.hex_f5.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08696
import Theorems.hex_ae.hex_7c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08697
import Theorems.hex_97.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08698
import Theorems.hex_b5.hex_02.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08699
import Theorems.hex_42.hex_92.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08700
import Theorems.hex_ee.hex_f0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08701
import Theorems.hex_cd.hex_71.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08702
import Theorems.hex_e2.hex_03.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08703
import Theorems.hex_76.hex_36.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08704
import Theorems.hex_6c.hex_47.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08705
import Theorems.hex_15.hex_6a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08706
import Theorems.hex_cd.hex_96.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08707
import Theorems.hex_75.hex_e3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08708
import Theorems.hex_02.hex_10.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08709
import Theorems.hex_ea.hex_56.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08710
import Theorems.hex_c4.hex_2c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08711
import Theorems.hex_b8.hex_47.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08712
import Theorems.hex_53.hex_3d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08713
import Theorems.hex_2a.hex_07.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08714
import Theorems.hex_30.hex_5c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08715
import Theorems.hex_af.hex_42.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08716
import Theorems.hex_8d.hex_85.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08717

theorem solution (n : Nat)
    (hn : 78908309765868443269 < n) (hupper : n <= 88937429173397375471) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_83670704066800660669 : n ≤ 83670704066800660669 then
    if h_81254622564983973779 : n ≤ 81254622564983973779 then
      if h_80072873675774635267 : n ≤ 80072873675774635267 then
        if h_79488459012643321807 : n ≤ 79488459012643321807 then
          if h_79101220505216809213 : n ≤ 79101220505216809213 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08669 n (by omega) (by omega)
          else
            if h_79294603416776721221 : n ≤ 79294603416776721221 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08670 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08671 n (by omega) (by omega)
        else
          if h_79682788048847759861 : n ≤ 79682788048847759861 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08672 n (by omega) (by omega)
          else
            if h_79877592824769741137 : n ≤ 79877592824769741137 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08673 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08674 n (by omega) (by omega)
      else
        if h_80661584042606879537 : n ≤ 80661584042606879537 then
          if h_80268631814242232087 : n ≤ 80268631814242232087 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08675 n (by omega) (by omega)
          else
            if h_80464867574824996199 : n ≤ 80464867574824996199 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08676 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08677 n (by omega) (by omega)
        else
          if h_80858781126132523357 : n ≤ 80858781126132523357 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08678 n (by omega) (by omega)
          else
            if h_81056460430200862837 : n ≤ 81056460430200862837 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08679 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08680 n (by omega) (by omega)
    else
      if h_82453813977716692417 : n ≤ 82453813977716692417 then
        if h_81852022820094101321 : n ≤ 81852022820094101321 then
          if h_81453269968445892053 : n ≤ 81453269968445892053 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08681 n (by omega) (by omega)
          else
            if h_81652402932664810333 : n ≤ 81652402932664810333 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08682 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08683 n (by omega) (by omega)
        else
          if h_82052130574841476453 : n ≤ 82052130574841476453 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08684 n (by omega) (by omega)
          else
            if h_82252727802038194763 : n ≤ 82252727802038194763 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08685 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08686 n (by omega) (by omega)
      else
        if h_83060030537390409101 : n ≤ 83060030537390409101 then
          if h_82655392908847600763 : n ≤ 82655392908847600763 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08687 n (by omega) (by omega)
          else
            if h_82857464460121135999 : n ≤ 82857464460121135999 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08688 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08689 n (by omega) (by omega)
        else
          if h_83263091608476578657 : n ≤ 83263091608476578657 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08690 n (by omega) (by omega)
          else
            if h_83466648856214588387 : n ≤ 83466648856214588387 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08691 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08692 n (by omega) (by omega)
  else
    if h_86158627674850747451 : n ≤ 86158627674850747451 then
      if h_84905554691841011633 : n ≤ 84905554691841011633 then
        if h_84285867928496568779 : n ≤ 84285867928496568779 then
          if h_83875258042194195113 : n ≤ 83875258042194195113 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08693 n (by omega) (by omega)
          else
            if h_84080312357477489003 : n ≤ 84080312357477489003 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08694 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08695 n (by omega) (by omega)
        else
          if h_84491925988347657271 : n ≤ 84491925988347657271 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08696 n (by omega) (by omega)
          else
            if h_84698487880665901661 : n ≤ 84698487880665901661 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08697 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08698 n (by omega) (by omega)
      else
        if h_85529797449360032009 : n ≤ 85529797449360032009 then
          if h_85113127759192232303 : n ≤ 85113127759192232303 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08699 n (by omega) (by omega)
          else
            if h_85321208132972000701 : n ≤ 85321208132972000701 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08700 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08701 n (by omega) (by omega)
        else
          if h_85738896249511059979 : n ≤ 85738896249511059979 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08702 n (by omega) (by omega)
          else
            if h_85948505952129944491 : n ≤ 85948505952129944491 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08703 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08704 n (by omega) (by omega)
    else
      if h_87430194860725025483 : n ≤ 87430194860725025483 then
        if h_86792083412090892469 : n ≤ 86792083412090892469 then
          if h_86369264289123833431 : n ≤ 86369264289123833431 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08705 n (by omega) (by omega)
          else
            if h_86580415740394765823 : n ≤ 86580415740394765823 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08706 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08707 n (by omega) (by omega)
        else
          if h_87004268365290821161 : n ≤ 87004268365290821161 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08708 n (by omega) (by omega)
          else
            if h_87216972238513064869 : n ≤ 87216972238513064869 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08709 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08710 n (by omega) (by omega)
      else
        if h_88072999013415786049 : n ≤ 88072999013415786049 then
          if h_87643940119935692777 : n ≤ 87643940119935692777 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08711 n (by omega) (by omega)
          else
            if h_87858207627058529909 : n ≤ 87858207627058529909 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08712 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08713 n (by omega) (by omega)
        else
          if h_88504158714198478373 : n ≤ 88504158714198478373 then
            if h_88288315784157557389 : n ≤ 88288315784157557389 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08714 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08715 n (by omega) (by omega)
          else
            if h_88720529557906519267 : n ≤ 88720529557906519267 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08716 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08717 n (by omega) (by omega)
