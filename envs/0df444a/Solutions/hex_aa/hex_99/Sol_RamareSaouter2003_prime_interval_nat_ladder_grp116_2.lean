-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp116
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:34.751363+00:00
-- url     : https://prove2.me/submissions/96de6530-c197-446f-9ec7-4eb199dbe30b

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_05.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05751
import Theorems.hex_aa.hex_a9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05752
import Theorems.hex_48.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05753
import Theorems.hex_dc.hex_4e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05754
import Theorems.hex_83.hex_11.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05755
import Theorems.hex_d8.hex_5c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05756
import Theorems.hex_bf.hex_d3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05757
import Theorems.hex_ac.hex_ff.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05758
import Theorems.hex_62.hex_be.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05759
import Theorems.hex_7d.hex_03.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05760
import Theorems.hex_c1.hex_df.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05761
import Theorems.hex_68.hex_24.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05762
import Theorems.hex_9c.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05763
import Theorems.hex_0b.hex_c4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05764
import Theorems.hex_20.hex_7e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05765
import Theorems.hex_1f.hex_0f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05766
import Theorems.hex_ea.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05767
import Theorems.hex_f6.hex_a6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05768
import Theorems.hex_eb.hex_0f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05769
import Theorems.hex_fa.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05770
import Theorems.hex_98.hex_4a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05771
import Theorems.hex_e9.hex_47.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05772
import Theorems.hex_6b.hex_d1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05773
import Theorems.hex_70.hex_05.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05774
import Theorems.hex_8a.hex_db.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05775
import Theorems.hex_3a.hex_f8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05776
import Theorems.hex_ed.hex_2f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05777
import Theorems.hex_b5.hex_1c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05778
import Theorems.hex_6e.hex_73.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05779
import Theorems.hex_67.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05780
import Theorems.hex_45.hex_12.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05781
import Theorems.hex_b5.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05782
import Theorems.hex_7b.hex_07.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05783
import Theorems.hex_64.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05784
import Theorems.hex_ab.hex_48.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05785
import Theorems.hex_86.hex_d1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05786
import Theorems.hex_9c.hex_8c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05787
import Theorems.hex_fc.hex_10.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05788
import Theorems.hex_a4.hex_1c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05789
import Theorems.hex_88.hex_06.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05790
import Theorems.hex_7e.hex_b9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05791
import Theorems.hex_24.hex_56.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05792
import Theorems.hex_1f.hex_d0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05793
import Theorems.hex_8d.hex_a8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05794
import Theorems.hex_58.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05795
import Theorems.hex_29.hex_f1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05796
import Theorems.hex_c2.hex_b7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05797
import Theorems.hex_02.hex_2c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05798
import Theorems.hex_b5.hex_0e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05799
import Theorems.hex_a2.hex_94.Thm_RamareSaouter2003_prime_interval_nat_ladder_c05800

theorem solution (n : Nat)
    (hn : 25933117750214453 < n) (hupper : n <= 29870561433150253) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_27832329855660383 : n ≤ 27832329855660383 then
    if h_26827998777647933 : n ≤ 26827998777647933 then
      if h_26376773648339063 : n ≤ 26376773648339063 then
        if h_26154007967938423 : n ≤ 26154007967938423 then
          if h_26006539990476803 : n ≤ 26006539990476803 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05751 n (by omega) (by omega)
          else
            if h_26080170348444973 : n ≤ 26080170348444973 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05752 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05753 n (by omega) (by omega)
        else
          if h_26228056195644403 : n ≤ 26228056195644403 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05754 n (by omega) (by omega)
          else
            if h_26302309008834953 : n ≤ 26302309008834953 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05755 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05756 n (by omega) (by omega)
      else
        if h_26601429646831517 : n ≤ 26601429646831517 then
          if h_26451447627655019 : n ≤ 26451447627655019 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05757 n (by omega) (by omega)
          else
            if h_26526337913342447 : n ≤ 26526337913342447 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05758 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05759 n (by omega) (by omega)
        else
          if h_26676740869841129 : n ≤ 26676740869841129 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05760 n (by omega) (by omega)
          else
            if h_26752264202954489 : n ≤ 26752264202954489 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05761 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05762 n (by omega) (by omega)
    else
      if h_27286943800394507 : n ≤ 27286943800394507 then
        if h_27056508066862457 : n ≤ 27056508066862457 then
          if h_26903956558578397 : n ≤ 26903956558578397 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05763 n (by omega) (by omega)
          else
            if h_26980119260380513 : n ≤ 26980119260380513 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05764 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05765 n (by omega) (by omega)
        else
          if h_27133110588425747 : n ≤ 27133110588425747 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05766 n (by omega) (by omega)
          else
            if h_27209925669284399 : n ≤ 27209925669284399 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05767 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05768 n (by omega) (by omega)
      else
        if h_27519357318504959 : n ≤ 27519357318504959 then
          if h_27364200485723557 : n ≤ 27364200485723557 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05769 n (by omega) (by omega)
          else
            if h_27441666091401923 : n ≤ 27441666091401923 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05770 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05771 n (by omega) (by omega)
        else
          if h_27675402961587169 : n ≤ 27675402961587169 then
            if h_27597269339849089 : n ≤ 27597269339849089 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05772 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05773 n (by omega) (by omega)
          else
            if h_27753752635691963 : n ≤ 27753752635691963 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05774 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05775 n (by omega) (by omega)
  else
    if h_28792674881097289 : n ≤ 28792674881097289 then
      if h_28308422381545091 : n ≤ 28308422381545091 then
        if h_28069343495992297 : n ≤ 28069343495992297 then
          if h_27911118725755787 : n ≤ 27911118725755787 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05776 n (by omega) (by omega)
          else
            if h_27990140758440127 : n ≤ 27990140758440127 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05777 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05778 n (by omega) (by omega)
        else
          if h_28148808166659227 : n ≤ 28148808166659227 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05779 n (by omega) (by omega)
          else
            if h_28228501067246453 : n ≤ 28228501067246453 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05780 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05781 n (by omega) (by omega)
      else
        if h_28549517062764619 : n ≤ 28549517062764619 then
          if h_28388558074513279 : n ≤ 28388558074513279 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05782 n (by omega) (by omega)
          else
            if h_28468913707696087 : n ≤ 28468913707696087 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05783 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05784 n (by omega) (by omega)
        else
          if h_28630334168107897 : n ≤ 28630334168107897 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05785 n (by omega) (by omega)
          else
            if h_28711390569795919 : n ≤ 28711390569795919 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05786 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05787 n (by omega) (by omega)
    else
      if h_29285233936089277 : n ≤ 29285233936089277 then
        if h_29037913511789893 : n ≤ 29037913511789893 then
          if h_28874188975646659 : n ≤ 28874188975646659 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05788 n (by omega) (by omega)
          else
            if h_28955936719744283 : n ≤ 28955936719744283 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05789 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05790 n (by omega) (by omega)
        else
          if h_29120123930271961 : n ≤ 29120123930271961 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05791 n (by omega) (by omega)
          else
            if h_29202555118792067 : n ≤ 29202555118792067 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05792 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05793 n (by omega) (by omega)
      else
        if h_29534670006963419 : n ≤ 29534670006963419 then
          if h_29368136872128143 : n ≤ 29368136872128143 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c05794 n (by omega) (by omega)
          else
            if h_29451285731483711 : n ≤ 29451285731483711 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05795 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05796 n (by omega) (by omega)
        else
          if h_29702146170264457 : n ≤ 29702146170264457 then
            if h_29618291251878233 : n ≤ 29618291251878233 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05797 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05798 n (by omega) (by omega)
          else
            if h_29786238366792287 : n ≤ 29786238366792287 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c05799 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c05800 n (by omega) (by omega)
