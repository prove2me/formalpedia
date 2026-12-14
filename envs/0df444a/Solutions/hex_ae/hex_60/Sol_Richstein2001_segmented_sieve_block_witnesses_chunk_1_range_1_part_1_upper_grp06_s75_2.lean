-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_s75
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:06:49.757219+00:00
-- url     : https://prove2.me/submissions/f8ee9eec-e8ff-4212-8d27-775981ca0c70

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_d0.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3701
import Theorems.hex_08.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3702
import Theorems.hex_15.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3703
import Theorems.hex_2c.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3704
import Theorems.hex_9d.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3705
import Theorems.hex_44.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3706
import Theorems.hex_15.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3707
import Theorems.hex_11.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3708
import Theorems.hex_54.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3709
import Theorems.hex_0a.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3710
import Theorems.hex_94.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3711
import Theorems.hex_0a.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3712
import Theorems.hex_eb.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3713
import Theorems.hex_f4.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3714
import Theorems.hex_2b.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3715
import Theorems.hex_5a.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3716
import Theorems.hex_f7.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3717
import Theorems.hex_e1.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3718
import Theorems.hex_c7.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3719
import Theorems.hex_e0.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3720
import Theorems.hex_b9.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3721
import Theorems.hex_44.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3722
import Theorems.hex_4d.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3723
import Theorems.hex_aa.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3724
import Theorems.hex_57.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3725
import Theorems.hex_09.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3726
import Theorems.hex_32.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3727
import Theorems.hex_99.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3728
import Theorems.hex_1b.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3729
import Theorems.hex_be.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3730
import Theorems.hex_2b.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3731
import Theorems.hex_b6.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3732
import Theorems.hex_de.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3733
import Theorems.hex_24.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3734
import Theorems.hex_0b.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3735
import Theorems.hex_83.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3736
import Theorems.hex_dd.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3737
import Theorems.hex_d9.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3738
import Theorems.hex_fe.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3739
import Theorems.hex_b2.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3740
import Theorems.hex_b6.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3741
import Theorems.hex_5e.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3742
import Theorems.hex_90.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3743
import Theorems.hex_ca.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3744
import Theorems.hex_3d.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3745
import Theorems.hex_aa.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3746
import Theorems.hex_34.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3747
import Theorems.hex_ea.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3748
import Theorems.hex_b2.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3749
import Theorems.hex_56.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3750

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50294500 <= b) (hhi : b < 50295000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50294750 : b < 50294750 then
    if h_50294620 : b < 50294620 then
      if h_50294560 : b < 50294560 then
        if h_50294530 : b < 50294530 then
          if h_50294510 : b < 50294510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3701 b hb (by omega) (by omega)
          else
            if h_50294520 : b < 50294520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3702 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3703 b hb (by omega) (by omega)
        else
          if h_50294540 : b < 50294540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3704 b hb (by omega) (by omega)
          else
            if h_50294550 : b < 50294550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3705 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3706 b hb (by omega) (by omega)
      else
        if h_50294590 : b < 50294590 then
          if h_50294570 : b < 50294570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3707 b hb (by omega) (by omega)
          else
            if h_50294580 : b < 50294580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3708 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3709 b hb (by omega) (by omega)
        else
          if h_50294600 : b < 50294600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3710 b hb (by omega) (by omega)
          else
            if h_50294610 : b < 50294610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3711 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3712 b hb (by omega) (by omega)
    else
      if h_50294680 : b < 50294680 then
        if h_50294650 : b < 50294650 then
          if h_50294630 : b < 50294630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3713 b hb (by omega) (by omega)
          else
            if h_50294640 : b < 50294640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3714 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3715 b hb (by omega) (by omega)
        else
          if h_50294660 : b < 50294660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3716 b hb (by omega) (by omega)
          else
            if h_50294670 : b < 50294670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3717 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3718 b hb (by omega) (by omega)
      else
        if h_50294710 : b < 50294710 then
          if h_50294690 : b < 50294690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3719 b hb (by omega) (by omega)
          else
            if h_50294700 : b < 50294700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3720 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3721 b hb (by omega) (by omega)
        else
          if h_50294730 : b < 50294730 then
            if h_50294720 : b < 50294720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3722 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3723 b hb (by omega) (by omega)
          else
            if h_50294740 : b < 50294740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3724 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3725 b hb (by omega) (by omega)
  else
    if h_50294870 : b < 50294870 then
      if h_50294810 : b < 50294810 then
        if h_50294780 : b < 50294780 then
          if h_50294760 : b < 50294760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3726 b hb (by omega) (by omega)
          else
            if h_50294770 : b < 50294770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3727 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3728 b hb (by omega) (by omega)
        else
          if h_50294790 : b < 50294790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3729 b hb (by omega) (by omega)
          else
            if h_50294800 : b < 50294800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3730 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3731 b hb (by omega) (by omega)
      else
        if h_50294840 : b < 50294840 then
          if h_50294820 : b < 50294820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3732 b hb (by omega) (by omega)
          else
            if h_50294830 : b < 50294830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3733 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3734 b hb (by omega) (by omega)
        else
          if h_50294850 : b < 50294850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3735 b hb (by omega) (by omega)
          else
            if h_50294860 : b < 50294860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3736 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3737 b hb (by omega) (by omega)
    else
      if h_50294930 : b < 50294930 then
        if h_50294900 : b < 50294900 then
          if h_50294880 : b < 50294880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3738 b hb (by omega) (by omega)
          else
            if h_50294890 : b < 50294890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3739 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3740 b hb (by omega) (by omega)
        else
          if h_50294910 : b < 50294910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3741 b hb (by omega) (by omega)
          else
            if h_50294920 : b < 50294920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3742 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3743 b hb (by omega) (by omega)
      else
        if h_50294960 : b < 50294960 then
          if h_50294940 : b < 50294940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3744 b hb (by omega) (by omega)
          else
            if h_50294950 : b < 50294950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3745 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3746 b hb (by omega) (by omega)
        else
          if h_50294980 : b < 50294980 then
            if h_50294970 : b < 50294970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3747 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3748 b hb (by omega) (by omega)
          else
            if h_50294990 : b < 50294990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3749 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k3750 b hb (by omega) (by omega)
