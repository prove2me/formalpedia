-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_s37
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T21:18:57.872179+00:00
-- url     : https://prove2.me/submissions/8f09cc0a-fc2e-40d9-b178-2c9fcfe358d8

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_fb.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1801
import Theorems.hex_de.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1802
import Theorems.hex_ef.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1803
import Theorems.hex_ea.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1804
import Theorems.hex_18.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1805
import Theorems.hex_b4.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1806
import Theorems.hex_b1.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1807
import Theorems.hex_3a.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1808
import Theorems.hex_0c.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1809
import Theorems.hex_ed.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1810
import Theorems.hex_91.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1811
import Theorems.hex_e3.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1812
import Theorems.hex_d6.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1813
import Theorems.hex_bf.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1814
import Theorems.hex_bc.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1815
import Theorems.hex_0f.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1816
import Theorems.hex_05.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1817
import Theorems.hex_be.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1818
import Theorems.hex_6a.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1819
import Theorems.hex_54.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1820
import Theorems.hex_d1.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1821
import Theorems.hex_97.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1822
import Theorems.hex_b3.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1823
import Theorems.hex_fe.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1824
import Theorems.hex_c5.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1825
import Theorems.hex_9b.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1826
import Theorems.hex_40.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1827
import Theorems.hex_95.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1828
import Theorems.hex_e0.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1829
import Theorems.hex_f2.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1830
import Theorems.hex_92.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1831
import Theorems.hex_b9.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1832
import Theorems.hex_2b.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1833
import Theorems.hex_f7.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1834
import Theorems.hex_9e.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1835
import Theorems.hex_b1.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1836
import Theorems.hex_ee.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1837
import Theorems.hex_1b.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1838
import Theorems.hex_ce.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1839
import Theorems.hex_3b.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1840
import Theorems.hex_54.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1841
import Theorems.hex_fe.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1842
import Theorems.hex_96.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1843
import Theorems.hex_81.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1844
import Theorems.hex_c8.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1845
import Theorems.hex_9f.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1846
import Theorems.hex_98.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1847
import Theorems.hex_d4.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1848
import Theorems.hex_ba.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1849
import Theorems.hex_55.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1850

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_s37` (blocks [51058000, 51058500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51058000 <= b) (hhi : b < 51058500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51058250 with h24 | h24
  · rcases Nat.lt_or_ge b 51058130 with h12 | h12
    · rcases Nat.lt_or_ge b 51058070 with h6 | h6
      · rcases Nat.lt_or_ge b 51058040 with h3 | h3
        · rcases Nat.lt_or_ge b 51058020 with h1 | h1
          · rcases Nat.lt_or_ge b 51058010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1801 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1802 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51058030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1803 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1804 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51058060 with h5 | h5
          · rcases Nat.lt_or_ge b 51058050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1805 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1806 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1807 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51058100 with h9 | h9
        · rcases Nat.lt_or_ge b 51058090 with h8 | h8
          · rcases Nat.lt_or_ge b 51058080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1808 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1809 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1810 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51058120 with h11 | h11
          · rcases Nat.lt_or_ge b 51058110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1811 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1812 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1813 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51058190 with h18 | h18
      · rcases Nat.lt_or_ge b 51058160 with h15 | h15
        · rcases Nat.lt_or_ge b 51058150 with h14 | h14
          · rcases Nat.lt_or_ge b 51058140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1814 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1815 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1816 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51058180 with h17 | h17
          · rcases Nat.lt_or_ge b 51058170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1817 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1818 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1819 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51058220 with h21 | h21
        · rcases Nat.lt_or_ge b 51058210 with h20 | h20
          · rcases Nat.lt_or_ge b 51058200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1820 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1821 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1822 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51058240 with h23 | h23
          · rcases Nat.lt_or_ge b 51058230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1823 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1824 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1825 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51058380 with h37 | h37
    · rcases Nat.lt_or_ge b 51058320 with h31 | h31
      · rcases Nat.lt_or_ge b 51058290 with h28 | h28
        · rcases Nat.lt_or_ge b 51058270 with h26 | h26
          · rcases Nat.lt_or_ge b 51058260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1826 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1827 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51058280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1828 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1829 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51058310 with h30 | h30
          · rcases Nat.lt_or_ge b 51058300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1830 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1831 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1832 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51058350 with h34 | h34
        · rcases Nat.lt_or_ge b 51058340 with h33 | h33
          · rcases Nat.lt_or_ge b 51058330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1833 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1834 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1835 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51058370 with h36 | h36
          · rcases Nat.lt_or_ge b 51058360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1836 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1837 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1838 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51058440 with h43 | h43
      · rcases Nat.lt_or_ge b 51058410 with h40 | h40
        · rcases Nat.lt_or_ge b 51058400 with h39 | h39
          · rcases Nat.lt_or_ge b 51058390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1839 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1840 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1841 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51058430 with h42 | h42
          · rcases Nat.lt_or_ge b 51058420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1842 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1843 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1844 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51058470 with h46 | h46
        · rcases Nat.lt_or_ge b 51058460 with h45 | h45
          · rcases Nat.lt_or_ge b 51058450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1845 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1846 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1847 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51058490 with h48 | h48
          · rcases Nat.lt_or_ge b 51058480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1848 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1849 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k1850 b hb (by omega) (by omega)
