-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_s56
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:38:54.600711+00:00
-- url     : https://prove2.me/submissions/1a3ea3a6-322b-44fd-bde3-7649dd54f273

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_bb.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2751
import Theorems.hex_46.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2752
import Theorems.hex_80.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2753
import Theorems.hex_b9.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2754
import Theorems.hex_87.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2755
import Theorems.hex_b5.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2756
import Theorems.hex_6c.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2757
import Theorems.hex_bf.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2758
import Theorems.hex_8c.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2759
import Theorems.hex_1b.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2760
import Theorems.hex_17.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2761
import Theorems.hex_9e.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2762
import Theorems.hex_06.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2763
import Theorems.hex_67.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2764
import Theorems.hex_51.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2765
import Theorems.hex_92.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2766
import Theorems.hex_ea.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2767
import Theorems.hex_56.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2768
import Theorems.hex_96.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2769
import Theorems.hex_89.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2770
import Theorems.hex_6c.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2771
import Theorems.hex_3c.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2772
import Theorems.hex_90.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2773
import Theorems.hex_f4.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2774
import Theorems.hex_35.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2775
import Theorems.hex_09.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2776
import Theorems.hex_e5.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2777
import Theorems.hex_7d.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2778
import Theorems.hex_eb.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2779
import Theorems.hex_56.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2780
import Theorems.hex_ec.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2781
import Theorems.hex_20.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2782
import Theorems.hex_32.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2783
import Theorems.hex_e1.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2784
import Theorems.hex_0b.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2785
import Theorems.hex_b4.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2786
import Theorems.hex_b5.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2787
import Theorems.hex_d9.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2788
import Theorems.hex_3f.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2789
import Theorems.hex_36.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2790
import Theorems.hex_1e.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2791
import Theorems.hex_f8.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2792
import Theorems.hex_7e.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2793
import Theorems.hex_5d.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2794
import Theorems.hex_b5.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2795
import Theorems.hex_e1.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2796
import Theorems.hex_83.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2797
import Theorems.hex_2b.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2798
import Theorems.hex_b9.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2799
import Theorems.hex_e3.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2800

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50780000 <= b) (hhi : b < 50780500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50780250 : b < 50780250 then
    if h_50780120 : b < 50780120 then
      if h_50780060 : b < 50780060 then
        if h_50780030 : b < 50780030 then
          if h_50780010 : b < 50780010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2751 b hb (by omega) (by omega)
          else
            if h_50780020 : b < 50780020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2752 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2753 b hb (by omega) (by omega)
        else
          if h_50780040 : b < 50780040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2754 b hb (by omega) (by omega)
          else
            if h_50780050 : b < 50780050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2755 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2756 b hb (by omega) (by omega)
      else
        if h_50780090 : b < 50780090 then
          if h_50780070 : b < 50780070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2757 b hb (by omega) (by omega)
          else
            if h_50780080 : b < 50780080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2758 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2759 b hb (by omega) (by omega)
        else
          if h_50780100 : b < 50780100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2760 b hb (by omega) (by omega)
          else
            if h_50780110 : b < 50780110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2761 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2762 b hb (by omega) (by omega)
    else
      if h_50780180 : b < 50780180 then
        if h_50780150 : b < 50780150 then
          if h_50780130 : b < 50780130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2763 b hb (by omega) (by omega)
          else
            if h_50780140 : b < 50780140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2764 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2765 b hb (by omega) (by omega)
        else
          if h_50780160 : b < 50780160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2766 b hb (by omega) (by omega)
          else
            if h_50780170 : b < 50780170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2767 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2768 b hb (by omega) (by omega)
      else
        if h_50780210 : b < 50780210 then
          if h_50780190 : b < 50780190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2769 b hb (by omega) (by omega)
          else
            if h_50780200 : b < 50780200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2770 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2771 b hb (by omega) (by omega)
        else
          if h_50780230 : b < 50780230 then
            if h_50780220 : b < 50780220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2772 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2773 b hb (by omega) (by omega)
          else
            if h_50780240 : b < 50780240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2774 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2775 b hb (by omega) (by omega)
  else
    if h_50780370 : b < 50780370 then
      if h_50780310 : b < 50780310 then
        if h_50780280 : b < 50780280 then
          if h_50780260 : b < 50780260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2776 b hb (by omega) (by omega)
          else
            if h_50780270 : b < 50780270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2777 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2778 b hb (by omega) (by omega)
        else
          if h_50780290 : b < 50780290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2779 b hb (by omega) (by omega)
          else
            if h_50780300 : b < 50780300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2780 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2781 b hb (by omega) (by omega)
      else
        if h_50780340 : b < 50780340 then
          if h_50780320 : b < 50780320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2782 b hb (by omega) (by omega)
          else
            if h_50780330 : b < 50780330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2783 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2784 b hb (by omega) (by omega)
        else
          if h_50780350 : b < 50780350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2785 b hb (by omega) (by omega)
          else
            if h_50780360 : b < 50780360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2786 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2787 b hb (by omega) (by omega)
    else
      if h_50780430 : b < 50780430 then
        if h_50780400 : b < 50780400 then
          if h_50780380 : b < 50780380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2788 b hb (by omega) (by omega)
          else
            if h_50780390 : b < 50780390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2789 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2790 b hb (by omega) (by omega)
        else
          if h_50780410 : b < 50780410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2791 b hb (by omega) (by omega)
          else
            if h_50780420 : b < 50780420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2792 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2793 b hb (by omega) (by omega)
      else
        if h_50780460 : b < 50780460 then
          if h_50780440 : b < 50780440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2794 b hb (by omega) (by omega)
          else
            if h_50780450 : b < 50780450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2795 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2796 b hb (by omega) (by omega)
        else
          if h_50780480 : b < 50780480 then
            if h_50780470 : b < 50780470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2797 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2798 b hb (by omega) (by omega)
          else
            if h_50780490 : b < 50780490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2799 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2800 b hb (by omega) (by omega)
