-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_s39
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-14T12:12:16.935129+00:00
-- url     : https://prove2.me/submissions/02e7a275-8914-4217-ac28-f6c218ce1740

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_b0.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1901
import Theorems.hex_89.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1902
import Theorems.hex_db.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1903
import Theorems.hex_c5.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1904
import Theorems.hex_de.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1905
import Theorems.hex_7e.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1906
import Theorems.hex_61.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1907
import Theorems.hex_a5.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1908
import Theorems.hex_db.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1909
import Theorems.hex_bb.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1910
import Theorems.hex_ce.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1911
import Theorems.hex_78.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1912
import Theorems.hex_07.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1913
import Theorems.hex_3e.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1914
import Theorems.hex_0c.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1915
import Theorems.hex_40.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1916
import Theorems.hex_6e.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1917
import Theorems.hex_03.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1918
import Theorems.hex_98.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1919
import Theorems.hex_59.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1920
import Theorems.hex_36.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1921
import Theorems.hex_dc.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1922
import Theorems.hex_e6.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1923
import Theorems.hex_73.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1924
import Theorems.hex_23.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1925
import Theorems.hex_46.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1926
import Theorems.hex_51.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1927
import Theorems.hex_7d.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1928
import Theorems.hex_5c.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1929
import Theorems.hex_ad.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1930
import Theorems.hex_cb.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1931
import Theorems.hex_14.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1932
import Theorems.hex_fd.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1933
import Theorems.hex_69.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1934
import Theorems.hex_56.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1935
import Theorems.hex_43.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1936
import Theorems.hex_ff.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1937
import Theorems.hex_cd.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1938
import Theorems.hex_ab.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1939
import Theorems.hex_05.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1940
import Theorems.hex_6c.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1941
import Theorems.hex_be.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1942
import Theorems.hex_7e.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1943
import Theorems.hex_41.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1944
import Theorems.hex_dc.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1945
import Theorems.hex_69.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1946
import Theorems.hex_d9.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1947
import Theorems.hex_e1.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1948
import Theorems.hex_8c.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1949
import Theorems.hex_16.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1950

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_s39` (blocks [51979000, 51979500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51979000 <= b) (hhi : b < 51979500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51979250 with h24 | h24
  · rcases Nat.lt_or_ge b 51979130 with h12 | h12
    · rcases Nat.lt_or_ge b 51979070 with h6 | h6
      · rcases Nat.lt_or_ge b 51979040 with h3 | h3
        · rcases Nat.lt_or_ge b 51979020 with h1 | h1
          · rcases Nat.lt_or_ge b 51979010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1901 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1902 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51979030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1903 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1904 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51979060 with h5 | h5
          · rcases Nat.lt_or_ge b 51979050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1905 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1906 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1907 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51979100 with h9 | h9
        · rcases Nat.lt_or_ge b 51979090 with h8 | h8
          · rcases Nat.lt_or_ge b 51979080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1908 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1909 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1910 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51979120 with h11 | h11
          · rcases Nat.lt_or_ge b 51979110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1911 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1912 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1913 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51979190 with h18 | h18
      · rcases Nat.lt_or_ge b 51979160 with h15 | h15
        · rcases Nat.lt_or_ge b 51979150 with h14 | h14
          · rcases Nat.lt_or_ge b 51979140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1914 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1915 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1916 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51979180 with h17 | h17
          · rcases Nat.lt_or_ge b 51979170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1917 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1918 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1919 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51979220 with h21 | h21
        · rcases Nat.lt_or_ge b 51979210 with h20 | h20
          · rcases Nat.lt_or_ge b 51979200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1920 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1921 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1922 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51979240 with h23 | h23
          · rcases Nat.lt_or_ge b 51979230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1923 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1924 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1925 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51979380 with h37 | h37
    · rcases Nat.lt_or_ge b 51979320 with h31 | h31
      · rcases Nat.lt_or_ge b 51979290 with h28 | h28
        · rcases Nat.lt_or_ge b 51979270 with h26 | h26
          · rcases Nat.lt_or_ge b 51979260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1926 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1927 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51979280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1928 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1929 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51979310 with h30 | h30
          · rcases Nat.lt_or_ge b 51979300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1930 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1931 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1932 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51979350 with h34 | h34
        · rcases Nat.lt_or_ge b 51979340 with h33 | h33
          · rcases Nat.lt_or_ge b 51979330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1933 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1934 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1935 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51979370 with h36 | h36
          · rcases Nat.lt_or_ge b 51979360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1936 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1937 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1938 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51979440 with h43 | h43
      · rcases Nat.lt_or_ge b 51979410 with h40 | h40
        · rcases Nat.lt_or_ge b 51979400 with h39 | h39
          · rcases Nat.lt_or_ge b 51979390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1939 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1940 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1941 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51979430 with h42 | h42
          · rcases Nat.lt_or_ge b 51979420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1942 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1943 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1944 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51979470 with h46 | h46
        · rcases Nat.lt_or_ge b 51979460 with h45 | h45
          · rcases Nat.lt_or_ge b 51979450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1945 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1946 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1947 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51979490 with h48 | h48
          · rcases Nat.lt_or_ge b 51979480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1948 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1949 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k1950 b hb (by omega) (by omega)
