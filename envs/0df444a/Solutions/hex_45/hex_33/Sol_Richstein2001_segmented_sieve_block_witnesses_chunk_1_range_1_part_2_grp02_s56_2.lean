-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_s56
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T15:52:50.470297+00:00
-- url     : https://prove2.me/submissions/ead6a3f1-be82-43c3-a4fc-59c865e69ea8

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_1f.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2751
import Theorems.hex_3a.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2752
import Theorems.hex_c2.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2753
import Theorems.hex_da.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2754
import Theorems.hex_ec.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2755
import Theorems.hex_bb.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2756
import Theorems.hex_8a.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2757
import Theorems.hex_31.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2758
import Theorems.hex_12.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2759
import Theorems.hex_09.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2760
import Theorems.hex_e5.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2761
import Theorems.hex_69.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2762
import Theorems.hex_a5.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2763
import Theorems.hex_a8.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2764
import Theorems.hex_ee.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2765
import Theorems.hex_74.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2766
import Theorems.hex_e0.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2767
import Theorems.hex_a4.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2768
import Theorems.hex_38.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2769
import Theorems.hex_3b.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2770
import Theorems.hex_a5.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2771
import Theorems.hex_cc.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2772
import Theorems.hex_f3.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2773
import Theorems.hex_b7.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2774
import Theorems.hex_07.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2775
import Theorems.hex_bf.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2776
import Theorems.hex_a3.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2777
import Theorems.hex_9e.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2778
import Theorems.hex_91.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2779
import Theorems.hex_0a.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2780
import Theorems.hex_5e.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2781
import Theorems.hex_d2.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2782
import Theorems.hex_84.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2783
import Theorems.hex_79.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2784
import Theorems.hex_79.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2785
import Theorems.hex_ff.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2786
import Theorems.hex_75.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2787
import Theorems.hex_84.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2788
import Theorems.hex_8b.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2789
import Theorems.hex_74.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2790
import Theorems.hex_69.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2791
import Theorems.hex_ec.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2792
import Theorems.hex_7a.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2793
import Theorems.hex_a3.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2794
import Theorems.hex_b1.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2795
import Theorems.hex_d3.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2796
import Theorems.hex_89.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2797
import Theorems.hex_11.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2798
import Theorems.hex_b5.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2799
import Theorems.hex_fa.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2800

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51067500 <= b) (hhi : b < 51068000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51067750 : b < 51067750 then
    if h_51067620 : b < 51067620 then
      if h_51067560 : b < 51067560 then
        if h_51067530 : b < 51067530 then
          if h_51067510 : b < 51067510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2751 b hb (by omega) (by omega)
          else
            if h_51067520 : b < 51067520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2752 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2753 b hb (by omega) (by omega)
        else
          if h_51067540 : b < 51067540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2754 b hb (by omega) (by omega)
          else
            if h_51067550 : b < 51067550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2755 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2756 b hb (by omega) (by omega)
      else
        if h_51067590 : b < 51067590 then
          if h_51067570 : b < 51067570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2757 b hb (by omega) (by omega)
          else
            if h_51067580 : b < 51067580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2758 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2759 b hb (by omega) (by omega)
        else
          if h_51067600 : b < 51067600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2760 b hb (by omega) (by omega)
          else
            if h_51067610 : b < 51067610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2761 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2762 b hb (by omega) (by omega)
    else
      if h_51067680 : b < 51067680 then
        if h_51067650 : b < 51067650 then
          if h_51067630 : b < 51067630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2763 b hb (by omega) (by omega)
          else
            if h_51067640 : b < 51067640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2764 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2765 b hb (by omega) (by omega)
        else
          if h_51067660 : b < 51067660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2766 b hb (by omega) (by omega)
          else
            if h_51067670 : b < 51067670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2767 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2768 b hb (by omega) (by omega)
      else
        if h_51067710 : b < 51067710 then
          if h_51067690 : b < 51067690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2769 b hb (by omega) (by omega)
          else
            if h_51067700 : b < 51067700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2770 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2771 b hb (by omega) (by omega)
        else
          if h_51067730 : b < 51067730 then
            if h_51067720 : b < 51067720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2772 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2773 b hb (by omega) (by omega)
          else
            if h_51067740 : b < 51067740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2774 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2775 b hb (by omega) (by omega)
  else
    if h_51067870 : b < 51067870 then
      if h_51067810 : b < 51067810 then
        if h_51067780 : b < 51067780 then
          if h_51067760 : b < 51067760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2776 b hb (by omega) (by omega)
          else
            if h_51067770 : b < 51067770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2777 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2778 b hb (by omega) (by omega)
        else
          if h_51067790 : b < 51067790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2779 b hb (by omega) (by omega)
          else
            if h_51067800 : b < 51067800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2780 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2781 b hb (by omega) (by omega)
      else
        if h_51067840 : b < 51067840 then
          if h_51067820 : b < 51067820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2782 b hb (by omega) (by omega)
          else
            if h_51067830 : b < 51067830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2783 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2784 b hb (by omega) (by omega)
        else
          if h_51067850 : b < 51067850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2785 b hb (by omega) (by omega)
          else
            if h_51067860 : b < 51067860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2786 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2787 b hb (by omega) (by omega)
    else
      if h_51067930 : b < 51067930 then
        if h_51067900 : b < 51067900 then
          if h_51067880 : b < 51067880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2788 b hb (by omega) (by omega)
          else
            if h_51067890 : b < 51067890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2789 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2790 b hb (by omega) (by omega)
        else
          if h_51067910 : b < 51067910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2791 b hb (by omega) (by omega)
          else
            if h_51067920 : b < 51067920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2792 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2793 b hb (by omega) (by omega)
      else
        if h_51067960 : b < 51067960 then
          if h_51067940 : b < 51067940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2794 b hb (by omega) (by omega)
          else
            if h_51067950 : b < 51067950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2795 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2796 b hb (by omega) (by omega)
        else
          if h_51067980 : b < 51067980 then
            if h_51067970 : b < 51067970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2797 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2798 b hb (by omega) (by omega)
          else
            if h_51067990 : b < 51067990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2799 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2800 b hb (by omega) (by omega)
