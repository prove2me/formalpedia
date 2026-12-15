-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp135
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:20.684174+00:00
-- url     : https://prove2.me/submissions/0d806cee-cfb3-491c-846b-482e88437188

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_ca.hex_da.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06701
import Theorems.hex_b5.hex_92.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06702
import Theorems.hex_28.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06703
import Theorems.hex_bb.hex_99.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06704
import Theorems.hex_ef.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06705
import Theorems.hex_3a.hex_32.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06706
import Theorems.hex_46.hex_e3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06707
import Theorems.hex_1a.hex_bf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06708
import Theorems.hex_a3.hex_3a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06709
import Theorems.hex_9b.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06710
import Theorems.hex_41.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06711
import Theorems.hex_46.hex_a6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06712
import Theorems.hex_3b.hex_a9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06713
import Theorems.hex_d6.hex_d0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06714
import Theorems.hex_07.hex_0a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06715
import Theorems.hex_66.hex_f8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06716
import Theorems.hex_f7.hex_46.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06717
import Theorems.hex_32.hex_85.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06718
import Theorems.hex_67.hex_0e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06719
import Theorems.hex_b7.hex_87.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06720
import Theorems.hex_67.hex_61.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06721
import Theorems.hex_75.hex_39.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06722
import Theorems.hex_d7.hex_9f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06723
import Theorems.hex_43.hex_9d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06724
import Theorems.hex_8e.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06725
import Theorems.hex_aa.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06726
import Theorems.hex_f8.hex_bb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06727
import Theorems.hex_15.hex_77.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06728
import Theorems.hex_c7.hex_b3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06729
import Theorems.hex_c6.hex_35.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06730
import Theorems.hex_b1.hex_10.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06731
import Theorems.hex_58.hex_b6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06732
import Theorems.hex_25.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06733
import Theorems.hex_14.hex_d2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06734
import Theorems.hex_84.hex_86.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06735
import Theorems.hex_c5.hex_30.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06736
import Theorems.hex_a2.hex_68.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06737
import Theorems.hex_f1.hex_c5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06738
import Theorems.hex_a6.hex_c4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06739
import Theorems.hex_00.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06740
import Theorems.hex_2e.hex_52.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06741
import Theorems.hex_c9.hex_a2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06742
import Theorems.hex_9b.hex_28.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06743
import Theorems.hex_ab.hex_e9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06744
import Theorems.hex_1e.hex_d5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06745
import Theorems.hex_4f.hex_6c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06746
import Theorems.hex_55.hex_16.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06747
import Theorems.hex_83.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06748
import Theorems.hex_b8.hex_b4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06749
import Theorems.hex_6a.hex_8e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06750

theorem solution (n : Nat)
    (hn : 380443069540112779 < n) (hupper : n <= 438210345612193751) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_408306544270352837 : n ≤ 408306544270352837 then
    if h_393571863333488401 : n ≤ 393571863333488401 then
      if h_386951760877669381 : n ≤ 386951760877669381 then
        if h_383683599387581149 : n ≤ 383683599387581149 then
          if h_381520173771939739 : n ≤ 381520173771939739 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06701 n (by omega) (by omega)
          else
            if h_382600354403736797 : n ≤ 382600354403736797 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06702 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06703 n (by omega) (by omega)
        else
          if h_384769904083925471 : n ≤ 384769904083925471 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06704 n (by omega) (by omega)
          else
            if h_385859297375747059 : n ≤ 385859297375747059 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06705 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06706 n (by omega) (by omega)
      else
        if h_390247754164011817 : n ≤ 390247754164011817 then
          if h_388047318656147659 : n ≤ 388047318656147659 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06707 n (by omega) (by omega)
          else
            if h_389145998359065421 : n ≤ 389145998359065421 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06708 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06709 n (by omega) (by omega)
        else
          if h_391352661527256071 : n ≤ 391352661527256071 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06710 n (by omega) (by omega)
          else
            if h_392460700668110447 : n ≤ 392460700668110447 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06711 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06712 n (by omega) (by omega)
    else
      if h_400305229951413461 : n ≤ 400305229951413461 then
        if h_396924270230393299 : n ≤ 396924270230393299 then
          if h_394686173577508523 : n ≤ 394686173577508523 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06713 n (by omega) (by omega)
          else
            if h_395803647090965719 : n ≤ 395803647090965719 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06714 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06715 n (by omega) (by omega)
        else
          if h_398048068734540073 : n ≤ 398048068734540073 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06716 n (by omega) (by omega)
          else
            if h_399175059362220497 : n ≤ 399175059362220497 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06717 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06718 n (by omega) (by omega)
      else
        if h_403714999367852093 : n ≤ 403714999367852093 then
          if h_401438596107862909 : n ≤ 401438596107862909 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06719 n (by omega) (by omega)
          else
            if h_402575191242375947 : n ≤ 402575191242375947 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06720 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06721 n (by omega) (by omega)
        else
          if h_406004290835229721 : n ≤ 406004290835229721 then
            if h_404858022213896579 : n ≤ 404858022213896579 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06722 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06723 n (by omega) (by omega)
          else
            if h_407153796752746061 : n ≤ 407153796752746061 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06724 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06725 n (by omega) (by omega)
  else
    if h_422396704835269487 : n ≤ 422396704835269487 then
      if h_415291803533430961 : n ≤ 415291803533430961 then
        if h_411784380843428183 : n ≤ 411784380843428183 then
          if h_409462574823330107 : n ≤ 409462574823330107 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06726 n (by omega) (by omega)
          else
            if h_410621842790988797 : n ≤ 410621842790988797 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06727 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06728 n (by omega) (by omega)
        else
          if h_412950249672860267 : n ≤ 412950249672860267 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06729 n (by omega) (by omega)
          else
            if h_414119323860596311 : n ≤ 414119323860596311 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06730 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06731 n (by omega) (by omega)
      else
        if h_418829181821281199 : n ≤ 418829181821281199 then
          if h_416467582312821433 : n ≤ 416467582312821433 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06732 n (by omega) (by omega)
          else
            if h_417646715140922947 : n ≤ 417646715140922947 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06733 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06734 n (by omega) (by omega)
        else
          if h_420014963765848559 : n ≤ 420014963765848559 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06735 n (by omega) (by omega)
          else
            if h_421204153425568651 : n ≤ 421204153425568651 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06736 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06737 n (by omega) (by omega)
    else
      if h_429623154746683129 : n ≤ 429623154746683129 then
        if h_425994616776543037 : n ≤ 425994616776543037 then
          if h_423592582203001241 : n ≤ 423592582203001241 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06738 n (by omega) (by omega)
          else
            if h_424791901974970597 : n ≤ 424791901974970597 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06739 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06740 n (by omega) (by omega)
        else
          if h_427200694494915247 : n ≤ 427200694494915247 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06741 n (by omega) (by omega)
          else
            if h_428410199972600969 : n ≤ 428410199972600969 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06742 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06743 n (by omega) (by omega)
      else
        if h_433282516412456573 : n ≤ 433282516412456573 then
          if h_430839463822163657 : n ≤ 430839463822163657 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06744 n (by omega) (by omega)
          else
            if h_432059289371417237 : n ≤ 432059289371417237 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06745 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06746 n (by omega) (by omega)
        else
          if h_435739477157053073 : n ≤ 435739477157053073 then
            if h_434509253762101633 : n ≤ 434509253762101633 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06747 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06748 n (by omega) (by omega)
          else
            if h_436973182138222291 : n ≤ 436973182138222291 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06749 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06750 n (by omega) (by omega)
