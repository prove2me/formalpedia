-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s76
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:04:23.581749+00:00
-- url     : https://prove2.me/submissions/886411b3-bf03-4c4d-8271-0b9e652edd2c

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_79.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3751
import Theorems.hex_30.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3752
import Theorems.hex_0f.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3753
import Theorems.hex_65.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3754
import Theorems.hex_55.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3755
import Theorems.hex_bf.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3756
import Theorems.hex_e0.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3757
import Theorems.hex_73.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3758
import Theorems.hex_6e.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3759
import Theorems.hex_ce.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3760
import Theorems.hex_72.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3761
import Theorems.hex_b2.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3762
import Theorems.hex_af.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3763
import Theorems.hex_f3.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3764
import Theorems.hex_27.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3765
import Theorems.hex_dd.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3766
import Theorems.hex_86.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3767
import Theorems.hex_cf.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3768
import Theorems.hex_c4.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3769
import Theorems.hex_57.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3770
import Theorems.hex_c0.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3771
import Theorems.hex_64.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3772
import Theorems.hex_28.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3773
import Theorems.hex_a7.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3774
import Theorems.hex_11.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3775
import Theorems.hex_84.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3776
import Theorems.hex_95.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3777
import Theorems.hex_7a.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3778
import Theorems.hex_6e.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3779
import Theorems.hex_09.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3780
import Theorems.hex_d1.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3781
import Theorems.hex_28.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3782
import Theorems.hex_6e.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3783
import Theorems.hex_90.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3784
import Theorems.hex_01.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3785
import Theorems.hex_e0.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3786
import Theorems.hex_06.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3787
import Theorems.hex_c1.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3788
import Theorems.hex_4d.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3789
import Theorems.hex_03.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3790
import Theorems.hex_fc.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3791
import Theorems.hex_5a.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3792
import Theorems.hex_fc.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3793
import Theorems.hex_2a.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3794
import Theorems.hex_eb.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3795
import Theorems.hex_29.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3796
import Theorems.hex_e6.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3797
import Theorems.hex_9a.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3798
import Theorems.hex_59.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3799
import Theorems.hex_f9.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3800

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51237500 <= b) (hhi : b < 51238000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51237750 : b < 51237750 then
    if h_51237620 : b < 51237620 then
      if h_51237560 : b < 51237560 then
        if h_51237530 : b < 51237530 then
          if h_51237510 : b < 51237510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3751 b hb (by omega) (by omega)
          else
            if h_51237520 : b < 51237520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3752 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3753 b hb (by omega) (by omega)
        else
          if h_51237540 : b < 51237540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3754 b hb (by omega) (by omega)
          else
            if h_51237550 : b < 51237550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3755 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3756 b hb (by omega) (by omega)
      else
        if h_51237590 : b < 51237590 then
          if h_51237570 : b < 51237570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3757 b hb (by omega) (by omega)
          else
            if h_51237580 : b < 51237580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3758 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3759 b hb (by omega) (by omega)
        else
          if h_51237600 : b < 51237600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3760 b hb (by omega) (by omega)
          else
            if h_51237610 : b < 51237610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3761 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3762 b hb (by omega) (by omega)
    else
      if h_51237680 : b < 51237680 then
        if h_51237650 : b < 51237650 then
          if h_51237630 : b < 51237630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3763 b hb (by omega) (by omega)
          else
            if h_51237640 : b < 51237640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3764 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3765 b hb (by omega) (by omega)
        else
          if h_51237660 : b < 51237660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3766 b hb (by omega) (by omega)
          else
            if h_51237670 : b < 51237670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3767 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3768 b hb (by omega) (by omega)
      else
        if h_51237710 : b < 51237710 then
          if h_51237690 : b < 51237690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3769 b hb (by omega) (by omega)
          else
            if h_51237700 : b < 51237700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3770 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3771 b hb (by omega) (by omega)
        else
          if h_51237730 : b < 51237730 then
            if h_51237720 : b < 51237720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3772 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3773 b hb (by omega) (by omega)
          else
            if h_51237740 : b < 51237740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3774 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3775 b hb (by omega) (by omega)
  else
    if h_51237870 : b < 51237870 then
      if h_51237810 : b < 51237810 then
        if h_51237780 : b < 51237780 then
          if h_51237760 : b < 51237760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3776 b hb (by omega) (by omega)
          else
            if h_51237770 : b < 51237770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3777 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3778 b hb (by omega) (by omega)
        else
          if h_51237790 : b < 51237790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3779 b hb (by omega) (by omega)
          else
            if h_51237800 : b < 51237800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3780 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3781 b hb (by omega) (by omega)
      else
        if h_51237840 : b < 51237840 then
          if h_51237820 : b < 51237820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3782 b hb (by omega) (by omega)
          else
            if h_51237830 : b < 51237830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3783 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3784 b hb (by omega) (by omega)
        else
          if h_51237850 : b < 51237850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3785 b hb (by omega) (by omega)
          else
            if h_51237860 : b < 51237860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3786 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3787 b hb (by omega) (by omega)
    else
      if h_51237930 : b < 51237930 then
        if h_51237900 : b < 51237900 then
          if h_51237880 : b < 51237880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3788 b hb (by omega) (by omega)
          else
            if h_51237890 : b < 51237890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3789 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3790 b hb (by omega) (by omega)
        else
          if h_51237910 : b < 51237910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3791 b hb (by omega) (by omega)
          else
            if h_51237920 : b < 51237920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3792 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3793 b hb (by omega) (by omega)
      else
        if h_51237960 : b < 51237960 then
          if h_51237940 : b < 51237940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3794 b hb (by omega) (by omega)
          else
            if h_51237950 : b < 51237950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3795 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3796 b hb (by omega) (by omega)
        else
          if h_51237980 : b < 51237980 then
            if h_51237970 : b < 51237970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3797 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3798 b hb (by omega) (by omega)
          else
            if h_51237990 : b < 51237990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3799 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3800 b hb (by omega) (by omega)
