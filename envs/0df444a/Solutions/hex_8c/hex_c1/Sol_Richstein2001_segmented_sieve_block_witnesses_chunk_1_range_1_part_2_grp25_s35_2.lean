-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_s35
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:07:50.43892+00:00
-- url     : https://prove2.me/submissions/0565b514-8885-4516-b640-2d538c76b561

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_f3.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1701
import Theorems.hex_aa.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1702
import Theorems.hex_a0.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1703
import Theorems.hex_e5.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1704
import Theorems.hex_7c.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1705
import Theorems.hex_20.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1706
import Theorems.hex_a1.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1707
import Theorems.hex_4c.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1708
import Theorems.hex_ee.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1709
import Theorems.hex_bb.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1710
import Theorems.hex_a5.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1711
import Theorems.hex_4d.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1712
import Theorems.hex_11.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1713
import Theorems.hex_9b.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1714
import Theorems.hex_8a.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1715
import Theorems.hex_7d.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1716
import Theorems.hex_ac.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1717
import Theorems.hex_f4.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1718
import Theorems.hex_a8.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1719
import Theorems.hex_92.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1720
import Theorems.hex_02.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1721
import Theorems.hex_d2.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1722
import Theorems.hex_34.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1723
import Theorems.hex_e0.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1724
import Theorems.hex_89.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1725
import Theorems.hex_ca.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1726
import Theorems.hex_39.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1727
import Theorems.hex_f0.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1728
import Theorems.hex_91.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1729
import Theorems.hex_c6.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1730
import Theorems.hex_17.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1731
import Theorems.hex_10.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1732
import Theorems.hex_f7.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1733
import Theorems.hex_a8.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1734
import Theorems.hex_f8.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1735
import Theorems.hex_62.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1736
import Theorems.hex_df.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1737
import Theorems.hex_8a.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1738
import Theorems.hex_33.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1739
import Theorems.hex_5f.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1740
import Theorems.hex_b9.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1741
import Theorems.hex_ea.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1742
import Theorems.hex_cd.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1743
import Theorems.hex_8e.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1744
import Theorems.hex_63.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1745
import Theorems.hex_0f.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1746
import Theorems.hex_8d.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1747
import Theorems.hex_8f.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1748
import Theorems.hex_b4.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1749
import Theorems.hex_5a.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1750

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51977000 <= b) (hhi : b < 51977500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51977250 : b < 51977250 then
    if h_51977120 : b < 51977120 then
      if h_51977060 : b < 51977060 then
        if h_51977030 : b < 51977030 then
          if h_51977010 : b < 51977010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1701 b hb (by omega) (by omega)
          else
            if h_51977020 : b < 51977020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1702 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1703 b hb (by omega) (by omega)
        else
          if h_51977040 : b < 51977040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1704 b hb (by omega) (by omega)
          else
            if h_51977050 : b < 51977050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1705 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1706 b hb (by omega) (by omega)
      else
        if h_51977090 : b < 51977090 then
          if h_51977070 : b < 51977070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1707 b hb (by omega) (by omega)
          else
            if h_51977080 : b < 51977080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1708 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1709 b hb (by omega) (by omega)
        else
          if h_51977100 : b < 51977100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1710 b hb (by omega) (by omega)
          else
            if h_51977110 : b < 51977110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1711 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1712 b hb (by omega) (by omega)
    else
      if h_51977180 : b < 51977180 then
        if h_51977150 : b < 51977150 then
          if h_51977130 : b < 51977130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1713 b hb (by omega) (by omega)
          else
            if h_51977140 : b < 51977140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1714 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1715 b hb (by omega) (by omega)
        else
          if h_51977160 : b < 51977160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1716 b hb (by omega) (by omega)
          else
            if h_51977170 : b < 51977170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1717 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1718 b hb (by omega) (by omega)
      else
        if h_51977210 : b < 51977210 then
          if h_51977190 : b < 51977190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1719 b hb (by omega) (by omega)
          else
            if h_51977200 : b < 51977200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1720 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1721 b hb (by omega) (by omega)
        else
          if h_51977230 : b < 51977230 then
            if h_51977220 : b < 51977220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1722 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1723 b hb (by omega) (by omega)
          else
            if h_51977240 : b < 51977240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1724 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1725 b hb (by omega) (by omega)
  else
    if h_51977370 : b < 51977370 then
      if h_51977310 : b < 51977310 then
        if h_51977280 : b < 51977280 then
          if h_51977260 : b < 51977260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1726 b hb (by omega) (by omega)
          else
            if h_51977270 : b < 51977270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1727 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1728 b hb (by omega) (by omega)
        else
          if h_51977290 : b < 51977290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1729 b hb (by omega) (by omega)
          else
            if h_51977300 : b < 51977300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1730 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1731 b hb (by omega) (by omega)
      else
        if h_51977340 : b < 51977340 then
          if h_51977320 : b < 51977320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1732 b hb (by omega) (by omega)
          else
            if h_51977330 : b < 51977330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1733 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1734 b hb (by omega) (by omega)
        else
          if h_51977350 : b < 51977350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1735 b hb (by omega) (by omega)
          else
            if h_51977360 : b < 51977360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1736 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1737 b hb (by omega) (by omega)
    else
      if h_51977430 : b < 51977430 then
        if h_51977400 : b < 51977400 then
          if h_51977380 : b < 51977380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1738 b hb (by omega) (by omega)
          else
            if h_51977390 : b < 51977390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1739 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1740 b hb (by omega) (by omega)
        else
          if h_51977410 : b < 51977410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1741 b hb (by omega) (by omega)
          else
            if h_51977420 : b < 51977420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1742 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1743 b hb (by omega) (by omega)
      else
        if h_51977460 : b < 51977460 then
          if h_51977440 : b < 51977440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1744 b hb (by omega) (by omega)
          else
            if h_51977450 : b < 51977450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1745 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1746 b hb (by omega) (by omega)
        else
          if h_51977480 : b < 51977480 then
            if h_51977470 : b < 51977470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1747 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1748 b hb (by omega) (by omega)
          else
            if h_51977490 : b < 51977490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1749 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1750 b hb (by omega) (by omega)
