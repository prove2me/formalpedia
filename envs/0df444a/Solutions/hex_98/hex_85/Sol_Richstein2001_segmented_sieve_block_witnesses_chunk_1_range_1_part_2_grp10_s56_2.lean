-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_s56
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:17:52.83523+00:00
-- url     : https://prove2.me/submissions/09ce0c35-bb7b-4c4a-b8e6-c46df8580d34

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_c6.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2751
import Theorems.hex_31.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2752
import Theorems.hex_d6.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2753
import Theorems.hex_57.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2754
import Theorems.hex_b0.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2755
import Theorems.hex_a4.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2756
import Theorems.hex_f9.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2757
import Theorems.hex_05.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2758
import Theorems.hex_94.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2759
import Theorems.hex_30.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2760
import Theorems.hex_d9.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2761
import Theorems.hex_85.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2762
import Theorems.hex_e0.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2763
import Theorems.hex_01.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2764
import Theorems.hex_4e.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2765
import Theorems.hex_b5.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2766
import Theorems.hex_7f.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2767
import Theorems.hex_dc.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2768
import Theorems.hex_8b.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2769
import Theorems.hex_ec.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2770
import Theorems.hex_b9.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2771
import Theorems.hex_22.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2772
import Theorems.hex_7d.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2773
import Theorems.hex_5f.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2774
import Theorems.hex_c2.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2775
import Theorems.hex_3c.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2776
import Theorems.hex_e4.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2777
import Theorems.hex_39.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2778
import Theorems.hex_0b.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2779
import Theorems.hex_9b.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2780
import Theorems.hex_8a.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2781
import Theorems.hex_b4.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2782
import Theorems.hex_4e.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2783
import Theorems.hex_a4.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2784
import Theorems.hex_fd.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2785
import Theorems.hex_9a.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2786
import Theorems.hex_04.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2787
import Theorems.hex_c4.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2788
import Theorems.hex_5d.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2789
import Theorems.hex_09.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2790
import Theorems.hex_d7.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2791
import Theorems.hex_0e.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2792
import Theorems.hex_4f.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2793
import Theorems.hex_e5.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2794
import Theorems.hex_8c.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2795
import Theorems.hex_23.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2796
import Theorems.hex_51.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2797
import Theorems.hex_7a.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2798
import Theorems.hex_12.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2799
import Theorems.hex_f5.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2800

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51387500 <= b) (hhi : b < 51388000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51387750 : b < 51387750 then
    if h_51387620 : b < 51387620 then
      if h_51387560 : b < 51387560 then
        if h_51387530 : b < 51387530 then
          if h_51387510 : b < 51387510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2751 b hb (by omega) (by omega)
          else
            if h_51387520 : b < 51387520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2752 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2753 b hb (by omega) (by omega)
        else
          if h_51387540 : b < 51387540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2754 b hb (by omega) (by omega)
          else
            if h_51387550 : b < 51387550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2755 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2756 b hb (by omega) (by omega)
      else
        if h_51387590 : b < 51387590 then
          if h_51387570 : b < 51387570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2757 b hb (by omega) (by omega)
          else
            if h_51387580 : b < 51387580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2758 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2759 b hb (by omega) (by omega)
        else
          if h_51387600 : b < 51387600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2760 b hb (by omega) (by omega)
          else
            if h_51387610 : b < 51387610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2761 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2762 b hb (by omega) (by omega)
    else
      if h_51387680 : b < 51387680 then
        if h_51387650 : b < 51387650 then
          if h_51387630 : b < 51387630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2763 b hb (by omega) (by omega)
          else
            if h_51387640 : b < 51387640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2764 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2765 b hb (by omega) (by omega)
        else
          if h_51387660 : b < 51387660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2766 b hb (by omega) (by omega)
          else
            if h_51387670 : b < 51387670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2767 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2768 b hb (by omega) (by omega)
      else
        if h_51387710 : b < 51387710 then
          if h_51387690 : b < 51387690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2769 b hb (by omega) (by omega)
          else
            if h_51387700 : b < 51387700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2770 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2771 b hb (by omega) (by omega)
        else
          if h_51387730 : b < 51387730 then
            if h_51387720 : b < 51387720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2772 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2773 b hb (by omega) (by omega)
          else
            if h_51387740 : b < 51387740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2774 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2775 b hb (by omega) (by omega)
  else
    if h_51387870 : b < 51387870 then
      if h_51387810 : b < 51387810 then
        if h_51387780 : b < 51387780 then
          if h_51387760 : b < 51387760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2776 b hb (by omega) (by omega)
          else
            if h_51387770 : b < 51387770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2777 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2778 b hb (by omega) (by omega)
        else
          if h_51387790 : b < 51387790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2779 b hb (by omega) (by omega)
          else
            if h_51387800 : b < 51387800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2780 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2781 b hb (by omega) (by omega)
      else
        if h_51387840 : b < 51387840 then
          if h_51387820 : b < 51387820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2782 b hb (by omega) (by omega)
          else
            if h_51387830 : b < 51387830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2783 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2784 b hb (by omega) (by omega)
        else
          if h_51387850 : b < 51387850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2785 b hb (by omega) (by omega)
          else
            if h_51387860 : b < 51387860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2786 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2787 b hb (by omega) (by omega)
    else
      if h_51387930 : b < 51387930 then
        if h_51387900 : b < 51387900 then
          if h_51387880 : b < 51387880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2788 b hb (by omega) (by omega)
          else
            if h_51387890 : b < 51387890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2789 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2790 b hb (by omega) (by omega)
        else
          if h_51387910 : b < 51387910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2791 b hb (by omega) (by omega)
          else
            if h_51387920 : b < 51387920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2792 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2793 b hb (by omega) (by omega)
      else
        if h_51387960 : b < 51387960 then
          if h_51387940 : b < 51387940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2794 b hb (by omega) (by omega)
          else
            if h_51387950 : b < 51387950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2795 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2796 b hb (by omega) (by omega)
        else
          if h_51387980 : b < 51387980 then
            if h_51387970 : b < 51387970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2797 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2798 b hb (by omega) (by omega)
          else
            if h_51387990 : b < 51387990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2799 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2800 b hb (by omega) (by omega)
