-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_s76
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:24:16.929329+00:00
-- url     : https://prove2.me/submissions/43a8fb3e-1fa9-433f-bae6-9edb1acd9a1e

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_9e.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3751
import Theorems.hex_f7.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3752
import Theorems.hex_c1.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3753
import Theorems.hex_d8.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3754
import Theorems.hex_48.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3755
import Theorems.hex_e6.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3756
import Theorems.hex_64.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3757
import Theorems.hex_32.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3758
import Theorems.hex_35.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3759
import Theorems.hex_fb.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3760
import Theorems.hex_4c.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3761
import Theorems.hex_47.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3762
import Theorems.hex_6e.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3763
import Theorems.hex_fe.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3764
import Theorems.hex_d3.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3765
import Theorems.hex_eb.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3766
import Theorems.hex_81.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3767
import Theorems.hex_5f.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3768
import Theorems.hex_2b.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3769
import Theorems.hex_2d.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3770
import Theorems.hex_51.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3771
import Theorems.hex_16.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3772
import Theorems.hex_89.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3773
import Theorems.hex_b1.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3774
import Theorems.hex_7c.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3775
import Theorems.hex_1b.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3776
import Theorems.hex_78.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3777
import Theorems.hex_21.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3778
import Theorems.hex_b3.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3779
import Theorems.hex_9a.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3780
import Theorems.hex_77.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3781
import Theorems.hex_1a.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3782
import Theorems.hex_9b.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3783
import Theorems.hex_60.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3784
import Theorems.hex_fe.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3785
import Theorems.hex_c4.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3786
import Theorems.hex_a8.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3787
import Theorems.hex_ae.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3788
import Theorems.hex_bc.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3789
import Theorems.hex_02.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3790
import Theorems.hex_73.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3791
import Theorems.hex_ce.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3792
import Theorems.hex_f5.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3793
import Theorems.hex_2d.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3794
import Theorems.hex_ae.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3795
import Theorems.hex_4b.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3796
import Theorems.hex_ae.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3797
import Theorems.hex_b1.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3798
import Theorems.hex_96.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3799
import Theorems.hex_2d.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3800

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50592000 <= b) (hhi : b < 50592500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50592250 : b < 50592250 then
    if h_50592120 : b < 50592120 then
      if h_50592060 : b < 50592060 then
        if h_50592030 : b < 50592030 then
          if h_50592010 : b < 50592010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3751 b hb (by omega) (by omega)
          else
            if h_50592020 : b < 50592020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3752 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3753 b hb (by omega) (by omega)
        else
          if h_50592040 : b < 50592040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3754 b hb (by omega) (by omega)
          else
            if h_50592050 : b < 50592050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3755 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3756 b hb (by omega) (by omega)
      else
        if h_50592090 : b < 50592090 then
          if h_50592070 : b < 50592070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3757 b hb (by omega) (by omega)
          else
            if h_50592080 : b < 50592080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3758 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3759 b hb (by omega) (by omega)
        else
          if h_50592100 : b < 50592100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3760 b hb (by omega) (by omega)
          else
            if h_50592110 : b < 50592110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3761 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3762 b hb (by omega) (by omega)
    else
      if h_50592180 : b < 50592180 then
        if h_50592150 : b < 50592150 then
          if h_50592130 : b < 50592130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3763 b hb (by omega) (by omega)
          else
            if h_50592140 : b < 50592140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3764 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3765 b hb (by omega) (by omega)
        else
          if h_50592160 : b < 50592160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3766 b hb (by omega) (by omega)
          else
            if h_50592170 : b < 50592170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3767 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3768 b hb (by omega) (by omega)
      else
        if h_50592210 : b < 50592210 then
          if h_50592190 : b < 50592190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3769 b hb (by omega) (by omega)
          else
            if h_50592200 : b < 50592200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3770 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3771 b hb (by omega) (by omega)
        else
          if h_50592230 : b < 50592230 then
            if h_50592220 : b < 50592220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3772 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3773 b hb (by omega) (by omega)
          else
            if h_50592240 : b < 50592240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3774 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3775 b hb (by omega) (by omega)
  else
    if h_50592370 : b < 50592370 then
      if h_50592310 : b < 50592310 then
        if h_50592280 : b < 50592280 then
          if h_50592260 : b < 50592260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3776 b hb (by omega) (by omega)
          else
            if h_50592270 : b < 50592270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3777 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3778 b hb (by omega) (by omega)
        else
          if h_50592290 : b < 50592290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3779 b hb (by omega) (by omega)
          else
            if h_50592300 : b < 50592300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3780 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3781 b hb (by omega) (by omega)
      else
        if h_50592340 : b < 50592340 then
          if h_50592320 : b < 50592320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3782 b hb (by omega) (by omega)
          else
            if h_50592330 : b < 50592330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3783 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3784 b hb (by omega) (by omega)
        else
          if h_50592350 : b < 50592350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3785 b hb (by omega) (by omega)
          else
            if h_50592360 : b < 50592360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3786 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3787 b hb (by omega) (by omega)
    else
      if h_50592430 : b < 50592430 then
        if h_50592400 : b < 50592400 then
          if h_50592380 : b < 50592380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3788 b hb (by omega) (by omega)
          else
            if h_50592390 : b < 50592390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3789 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3790 b hb (by omega) (by omega)
        else
          if h_50592410 : b < 50592410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3791 b hb (by omega) (by omega)
          else
            if h_50592420 : b < 50592420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3792 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3793 b hb (by omega) (by omega)
      else
        if h_50592460 : b < 50592460 then
          if h_50592440 : b < 50592440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3794 b hb (by omega) (by omega)
          else
            if h_50592450 : b < 50592450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3795 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3796 b hb (by omega) (by omega)
        else
          if h_50592480 : b < 50592480 then
            if h_50592470 : b < 50592470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3797 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3798 b hb (by omega) (by omega)
          else
            if h_50592490 : b < 50592490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3799 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k3800 b hb (by omega) (by omega)
