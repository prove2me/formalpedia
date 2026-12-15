-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp076
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:13:33.272272+00:00
-- url     : https://prove2.me/submissions/f6268177-7932-4aaa-af09-dd6202396865

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_0d.hex_cf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03751
import Theorems.hex_cd.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03752
import Theorems.hex_a4.hex_1a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03753
import Theorems.hex_ce.hex_00.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03754
import Theorems.hex_f0.hex_84.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03755
import Theorems.hex_19.hex_b2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03756
import Theorems.hex_c1.hex_00.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03757
import Theorems.hex_4e.hex_19.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03758
import Theorems.hex_48.hex_c5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03759
import Theorems.hex_6c.hex_ec.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03760
import Theorems.hex_ae.hex_22.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03761
import Theorems.hex_69.hex_bb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03762
import Theorems.hex_51.hex_83.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03763
import Theorems.hex_c8.hex_80.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03764
import Theorems.hex_58.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03765
import Theorems.hex_54.hex_5d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03766
import Theorems.hex_de.hex_c3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03767
import Theorems.hex_7e.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03768
import Theorems.hex_3c.hex_0f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03769
import Theorems.hex_e7.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03770
import Theorems.hex_29.hex_9a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03771
import Theorems.hex_fe.hex_9f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03772
import Theorems.hex_b1.hex_df.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03773
import Theorems.hex_56.hex_e3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03774
import Theorems.hex_8b.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03775
import Theorems.hex_e6.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03776
import Theorems.hex_68.hex_26.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03777
import Theorems.hex_3d.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03778
import Theorems.hex_3e.hex_20.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03779
import Theorems.hex_b4.hex_fe.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03780
import Theorems.hex_a4.hex_a8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03781
import Theorems.hex_53.hex_5b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03782
import Theorems.hex_f7.hex_3e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03783
import Theorems.hex_b3.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03784
import Theorems.hex_31.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03785
import Theorems.hex_65.hex_79.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03786
import Theorems.hex_b5.hex_f1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03787
import Theorems.hex_5f.hex_10.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03788
import Theorems.hex_dc.hex_f9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03789
import Theorems.hex_61.hex_db.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03790
import Theorems.hex_6d.hex_21.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03791
import Theorems.hex_5b.hex_8f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03792
import Theorems.hex_e9.hex_6b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03793
import Theorems.hex_b6.hex_22.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03794
import Theorems.hex_c6.hex_0c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03795
import Theorems.hex_dd.hex_dc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03796
import Theorems.hex_39.hex_0c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03797
import Theorems.hex_5e.hex_32.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03798
import Theorems.hex_2a.hex_e3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03799
import Theorems.hex_36.hex_45.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03800

theorem solution (n : Nat)
    (hn : 96869306228069 < n) (hupper : n <= 109611978750817) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_103043856370751 : n ≤ 103043856370751 then
    if h_99785497791277 : n ≤ 99785497791277 then
      if h_98316590373427 : n ≤ 98316590373427 then
        if h_97590265396639 : n ≤ 97590265396639 then
          if h_97109032202893 : n ≤ 97109032202893 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03751 n (by omega) (by omega)
          else
            if h_97349351436443 : n ≤ 97349351436443 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03752 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03753 n (by omega) (by omega)
        else
          if h_97831775555329 : n ≤ 97831775555329 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03754 n (by omega) (by omega)
          else
            if h_98073883387873 : n ≤ 98073883387873 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03755 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03756 n (by omega) (by omega)
      else
        if h_99048321094033 : n ≤ 99048321094033 then
          if h_98559897994801 : n ≤ 98559897994801 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03757 n (by omega) (by omega)
          else
            if h_98803807738343 : n ≤ 98803807738343 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03758 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03759 n (by omega) (by omega)
        else
          if h_99293439555899 : n ≤ 99293439555899 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03760 n (by omega) (by omega)
          else
            if h_99539164621321 : n ≤ 99539164621321 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03761 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03762 n (by omega) (by omega)
    else
      if h_101276351546197 : n ≤ 101276351546197 then
        if h_100528160997401 : n ≤ 100528160997401 then
          if h_100032440571023 : n ≤ 100032440571023 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03763 n (by omega) (by omega)
          else
            if h_100279994468987 : n ≤ 100279994468987 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03764 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03765 n (by omega) (by omega)
        else
          if h_100776941672549 : n ≤ 100776941672549 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03766 n (by omega) (by omega)
          else
            if h_101026338014311 : n ≤ 101026338014311 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03767 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03768 n (by omega) (by omega)
      else
        if h_102030110575199 : n ≤ 102030110575199 then
          if h_101526983795623 : n ≤ 101526983795623 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03769 n (by omega) (by omega)
          else
            if h_101778236293403 : n ≤ 101778236293403 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03770 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03771 n (by omega) (by omega)
        else
          if h_102535730648497 : n ≤ 102535730648497 then
            if h_102282608179369 : n ≤ 102282608179369 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03772 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03773 n (by omega) (by omega)
          else
            if h_102789479528971 : n ≤ 102789479528971 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03774 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03775 n (by omega) (by omega)
  else
    if h_106145929012367 : n ≤ 106145929012367 then
      if h_104583391910611 : n ≤ 104583391910611 then
        if h_103810770225521 : n ≤ 103810770225521 then
          if h_103298862728291 : n ≤ 103298862728291 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03776 n (by omega) (by omega)
          else
            if h_103554500159309 : n ≤ 103554500159309 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03777 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03778 n (by omega) (by omega)
        else
          if h_104067674492527 : n ≤ 104067674492527 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03779 n (by omega) (by omega)
          else
            if h_104325214529797 : n ≤ 104325214529797 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03780 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03781 n (by omega) (by omega)
      else
        if h_105361763907229 : n ≤ 105361763907229 then
          if h_104842208212471 : n ≤ 104842208212471 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03782 n (by omega) (by omega)
          else
            if h_105101665016207 : n ≤ 105101665016207 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03783 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03784 n (by omega) (by omega)
        else
          if h_105622506474257 : n ≤ 105622506474257 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03785 n (by omega) (by omega)
          else
            if h_105883894310459 : n ≤ 105883894310459 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03786 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03787 n (by omega) (by omega)
    else
      if h_107731811333309 : n ≤ 107731811333309 then
        if h_106935930342251 : n ≤ 106935930342251 then
          if h_106408612181197 : n ≤ 106408612181197 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03788 n (by omega) (by omega)
          else
            if h_106671945421507 : n ≤ 106671945421507 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03789 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03790 n (by omega) (by omega)
        else
          if h_107200568556019 : n ≤ 107200568556019 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03791 n (by omega) (by omega)
          else
            if h_107465861679331 : n ≤ 107465861679331 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03792 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03793 n (by omega) (by omega)
      else
        if h_108533615745587 : n ≤ 108533615745587 then
          if h_107998419142391 : n ≤ 107998419142391 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03794 n (by omega) (by omega)
          else
            if h_108265686735601 : n ≤ 108265686735601 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03795 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03796 n (by omega) (by omega)
        else
          if h_109071464567257 : n ≤ 109071464567257 then
            if h_108802207809167 : n ≤ 108802207809167 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03797 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03798 n (by omega) (by omega)
          else
            if h_109341387664811 : n ≤ 109341387664811 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03799 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03800 n (by omega) (by omega)
