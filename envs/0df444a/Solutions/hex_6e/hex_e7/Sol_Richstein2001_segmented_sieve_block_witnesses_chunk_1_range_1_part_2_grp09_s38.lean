-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_s38
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-12T21:11:37.560956+00:00
-- url     : https://prove2.me/submissions/0fbd49b3-53ab-4e31-b4b5-10f98d8b06d0

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_66.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1851
import Theorems.hex_98.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1852
import Theorems.hex_85.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1853
import Theorems.hex_62.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1854
import Theorems.hex_86.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1855
import Theorems.hex_9c.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1856
import Theorems.hex_17.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1857
import Theorems.hex_54.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1858
import Theorems.hex_9a.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1859
import Theorems.hex_6f.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1860
import Theorems.hex_e5.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1861
import Theorems.hex_86.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1862
import Theorems.hex_15.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1863
import Theorems.hex_3d.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1864
import Theorems.hex_45.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1865
import Theorems.hex_d4.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1866
import Theorems.hex_8d.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1867
import Theorems.hex_af.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1868
import Theorems.hex_df.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1869
import Theorems.hex_35.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1870
import Theorems.hex_65.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1871
import Theorems.hex_5b.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1872
import Theorems.hex_88.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1873
import Theorems.hex_9e.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1874
import Theorems.hex_c0.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1875
import Theorems.hex_1a.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1876
import Theorems.hex_f0.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1877
import Theorems.hex_d8.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1878
import Theorems.hex_7a.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1879
import Theorems.hex_36.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1880
import Theorems.hex_80.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1881
import Theorems.hex_b8.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1882
import Theorems.hex_85.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1883
import Theorems.hex_69.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1884
import Theorems.hex_21.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1885
import Theorems.hex_a0.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1886
import Theorems.hex_09.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1887
import Theorems.hex_9f.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1888
import Theorems.hex_61.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1889
import Theorems.hex_40.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1890
import Theorems.hex_b7.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1891
import Theorems.hex_c1.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1892
import Theorems.hex_86.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1893
import Theorems.hex_a9.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1894
import Theorems.hex_6d.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1895
import Theorems.hex_40.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1896
import Theorems.hex_13.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1897
import Theorems.hex_11.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1898
import Theorems.hex_3a.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1899
import Theorems.hex_6f.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1900

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_s38` (blocks [51338500, 51339000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51338500 <= b) (hhi : b < 51339000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51338750 with h24 | h24
  · rcases Nat.lt_or_ge b 51338630 with h12 | h12
    · rcases Nat.lt_or_ge b 51338570 with h6 | h6
      · rcases Nat.lt_or_ge b 51338540 with h3 | h3
        · rcases Nat.lt_or_ge b 51338520 with h1 | h1
          · rcases Nat.lt_or_ge b 51338510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1851 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1852 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51338530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1853 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1854 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51338560 with h5 | h5
          · rcases Nat.lt_or_ge b 51338550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1855 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1856 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1857 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51338600 with h9 | h9
        · rcases Nat.lt_or_ge b 51338590 with h8 | h8
          · rcases Nat.lt_or_ge b 51338580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1858 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1859 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1860 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51338620 with h11 | h11
          · rcases Nat.lt_or_ge b 51338610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1861 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1862 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1863 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51338690 with h18 | h18
      · rcases Nat.lt_or_ge b 51338660 with h15 | h15
        · rcases Nat.lt_or_ge b 51338650 with h14 | h14
          · rcases Nat.lt_or_ge b 51338640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1864 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1865 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1866 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51338680 with h17 | h17
          · rcases Nat.lt_or_ge b 51338670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1867 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1868 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1869 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51338720 with h21 | h21
        · rcases Nat.lt_or_ge b 51338710 with h20 | h20
          · rcases Nat.lt_or_ge b 51338700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1870 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1871 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1872 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51338740 with h23 | h23
          · rcases Nat.lt_or_ge b 51338730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1873 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1874 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1875 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51338880 with h37 | h37
    · rcases Nat.lt_or_ge b 51338820 with h31 | h31
      · rcases Nat.lt_or_ge b 51338790 with h28 | h28
        · rcases Nat.lt_or_ge b 51338770 with h26 | h26
          · rcases Nat.lt_or_ge b 51338760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1876 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1877 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51338780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1878 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1879 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51338810 with h30 | h30
          · rcases Nat.lt_or_ge b 51338800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1880 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1881 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1882 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51338850 with h34 | h34
        · rcases Nat.lt_or_ge b 51338840 with h33 | h33
          · rcases Nat.lt_or_ge b 51338830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1883 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1884 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1885 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51338870 with h36 | h36
          · rcases Nat.lt_or_ge b 51338860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1886 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1887 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1888 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51338940 with h43 | h43
      · rcases Nat.lt_or_ge b 51338910 with h40 | h40
        · rcases Nat.lt_or_ge b 51338900 with h39 | h39
          · rcases Nat.lt_or_ge b 51338890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1889 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1890 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1891 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51338930 with h42 | h42
          · rcases Nat.lt_or_ge b 51338920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1892 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1893 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1894 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51338970 with h46 | h46
        · rcases Nat.lt_or_ge b 51338960 with h45 | h45
          · rcases Nat.lt_or_ge b 51338950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1895 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1896 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1897 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51338990 with h48 | h48
          · rcases Nat.lt_or_ge b 51338980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1898 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1899 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k1900 b hb (by omega) (by omega)
