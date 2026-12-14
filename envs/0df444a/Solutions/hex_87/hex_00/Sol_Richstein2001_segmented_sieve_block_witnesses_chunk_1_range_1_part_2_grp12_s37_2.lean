-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s37
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:23:25.183708+00:00
-- url     : https://prove2.me/submissions/f47aa5da-8b6d-484c-844b-c5c802bff066

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_ec.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1801
import Theorems.hex_07.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1802
import Theorems.hex_6e.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1803
import Theorems.hex_30.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1804
import Theorems.hex_87.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1805
import Theorems.hex_af.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1806
import Theorems.hex_b6.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1807
import Theorems.hex_4f.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1808
import Theorems.hex_be.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1809
import Theorems.hex_36.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1810
import Theorems.hex_bb.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1811
import Theorems.hex_fd.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1812
import Theorems.hex_c6.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1813
import Theorems.hex_6e.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1814
import Theorems.hex_c2.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1815
import Theorems.hex_9b.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1816
import Theorems.hex_8a.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1817
import Theorems.hex_d8.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1818
import Theorems.hex_f6.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1819
import Theorems.hex_16.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1820
import Theorems.hex_f8.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1821
import Theorems.hex_6c.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1822
import Theorems.hex_d8.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1823
import Theorems.hex_41.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1824
import Theorems.hex_1a.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1825
import Theorems.hex_70.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1826
import Theorems.hex_b0.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1827
import Theorems.hex_01.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1828
import Theorems.hex_19.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1829
import Theorems.hex_c6.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1830
import Theorems.hex_85.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1831
import Theorems.hex_17.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1832
import Theorems.hex_15.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1833
import Theorems.hex_46.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1834
import Theorems.hex_b2.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1835
import Theorems.hex_21.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1836
import Theorems.hex_c9.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1837
import Theorems.hex_2e.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1838
import Theorems.hex_49.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1839
import Theorems.hex_a7.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1840
import Theorems.hex_d8.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1841
import Theorems.hex_07.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1842
import Theorems.hex_60.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1843
import Theorems.hex_dc.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1844
import Theorems.hex_8e.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1845
import Theorems.hex_fb.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1846
import Theorems.hex_0a.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1847
import Theorems.hex_eb.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1848
import Theorems.hex_42.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1849
import Theorems.hex_cf.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1850

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51458000 <= b) (hhi : b < 51458500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51458250 : b < 51458250 then
    if h_51458120 : b < 51458120 then
      if h_51458060 : b < 51458060 then
        if h_51458030 : b < 51458030 then
          if h_51458010 : b < 51458010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1801 b hb (by omega) (by omega)
          else
            if h_51458020 : b < 51458020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1802 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1803 b hb (by omega) (by omega)
        else
          if h_51458040 : b < 51458040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1804 b hb (by omega) (by omega)
          else
            if h_51458050 : b < 51458050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1805 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1806 b hb (by omega) (by omega)
      else
        if h_51458090 : b < 51458090 then
          if h_51458070 : b < 51458070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1807 b hb (by omega) (by omega)
          else
            if h_51458080 : b < 51458080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1808 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1809 b hb (by omega) (by omega)
        else
          if h_51458100 : b < 51458100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1810 b hb (by omega) (by omega)
          else
            if h_51458110 : b < 51458110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1811 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1812 b hb (by omega) (by omega)
    else
      if h_51458180 : b < 51458180 then
        if h_51458150 : b < 51458150 then
          if h_51458130 : b < 51458130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1813 b hb (by omega) (by omega)
          else
            if h_51458140 : b < 51458140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1814 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1815 b hb (by omega) (by omega)
        else
          if h_51458160 : b < 51458160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1816 b hb (by omega) (by omega)
          else
            if h_51458170 : b < 51458170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1817 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1818 b hb (by omega) (by omega)
      else
        if h_51458210 : b < 51458210 then
          if h_51458190 : b < 51458190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1819 b hb (by omega) (by omega)
          else
            if h_51458200 : b < 51458200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1820 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1821 b hb (by omega) (by omega)
        else
          if h_51458230 : b < 51458230 then
            if h_51458220 : b < 51458220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1822 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1823 b hb (by omega) (by omega)
          else
            if h_51458240 : b < 51458240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1824 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1825 b hb (by omega) (by omega)
  else
    if h_51458370 : b < 51458370 then
      if h_51458310 : b < 51458310 then
        if h_51458280 : b < 51458280 then
          if h_51458260 : b < 51458260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1826 b hb (by omega) (by omega)
          else
            if h_51458270 : b < 51458270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1827 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1828 b hb (by omega) (by omega)
        else
          if h_51458290 : b < 51458290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1829 b hb (by omega) (by omega)
          else
            if h_51458300 : b < 51458300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1830 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1831 b hb (by omega) (by omega)
      else
        if h_51458340 : b < 51458340 then
          if h_51458320 : b < 51458320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1832 b hb (by omega) (by omega)
          else
            if h_51458330 : b < 51458330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1833 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1834 b hb (by omega) (by omega)
        else
          if h_51458350 : b < 51458350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1835 b hb (by omega) (by omega)
          else
            if h_51458360 : b < 51458360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1836 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1837 b hb (by omega) (by omega)
    else
      if h_51458430 : b < 51458430 then
        if h_51458400 : b < 51458400 then
          if h_51458380 : b < 51458380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1838 b hb (by omega) (by omega)
          else
            if h_51458390 : b < 51458390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1839 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1840 b hb (by omega) (by omega)
        else
          if h_51458410 : b < 51458410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1841 b hb (by omega) (by omega)
          else
            if h_51458420 : b < 51458420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1842 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1843 b hb (by omega) (by omega)
      else
        if h_51458460 : b < 51458460 then
          if h_51458440 : b < 51458440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1844 b hb (by omega) (by omega)
          else
            if h_51458450 : b < 51458450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1845 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1846 b hb (by omega) (by omega)
        else
          if h_51458480 : b < 51458480 then
            if h_51458470 : b < 51458470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1847 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1848 b hb (by omega) (by omega)
          else
            if h_51458490 : b < 51458490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1849 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1850 b hb (by omega) (by omega)
