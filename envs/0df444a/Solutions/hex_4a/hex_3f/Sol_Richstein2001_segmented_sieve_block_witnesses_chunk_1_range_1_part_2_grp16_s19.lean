-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s19
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-14T09:58:55.22792+00:00
-- url     : https://prove2.me/submissions/9fcf5043-3789-41b7-9606-15e2b933b3e1

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_ed.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0901
import Theorems.hex_a6.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0902
import Theorems.hex_c9.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0903
import Theorems.hex_93.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0904
import Theorems.hex_2e.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0905
import Theorems.hex_2c.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0906
import Theorems.hex_98.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0907
import Theorems.hex_f6.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0908
import Theorems.hex_30.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0909
import Theorems.hex_2c.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0910
import Theorems.hex_35.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0911
import Theorems.hex_1b.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0912
import Theorems.hex_f6.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0913
import Theorems.hex_80.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0914
import Theorems.hex_c0.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0915
import Theorems.hex_75.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0916
import Theorems.hex_02.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0917
import Theorems.hex_f5.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0918
import Theorems.hex_96.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0919
import Theorems.hex_7a.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0920
import Theorems.hex_62.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0921
import Theorems.hex_9f.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0922
import Theorems.hex_eb.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0923
import Theorems.hex_ec.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0924
import Theorems.hex_e4.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0925
import Theorems.hex_e4.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0926
import Theorems.hex_19.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0927
import Theorems.hex_e1.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0928
import Theorems.hex_96.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0929
import Theorems.hex_42.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0930
import Theorems.hex_ae.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0931
import Theorems.hex_e1.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0932
import Theorems.hex_00.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0933
import Theorems.hex_1e.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0934
import Theorems.hex_b1.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0935
import Theorems.hex_8a.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0936
import Theorems.hex_60.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0937
import Theorems.hex_b7.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0938
import Theorems.hex_6c.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0939
import Theorems.hex_da.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0940
import Theorems.hex_3e.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0941
import Theorems.hex_b3.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0942
import Theorems.hex_d6.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0943
import Theorems.hex_12.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0944
import Theorems.hex_4e.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0945
import Theorems.hex_35.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0946
import Theorems.hex_f3.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0947
import Theorems.hex_d5.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0948
import Theorems.hex_8d.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0949
import Theorems.hex_c5.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0950

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s19` (blocks [51609000, 51609500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51609000 <= b) (hhi : b < 51609500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51609250 with h24 | h24
  · rcases Nat.lt_or_ge b 51609130 with h12 | h12
    · rcases Nat.lt_or_ge b 51609070 with h6 | h6
      · rcases Nat.lt_or_ge b 51609040 with h3 | h3
        · rcases Nat.lt_or_ge b 51609020 with h1 | h1
          · rcases Nat.lt_or_ge b 51609010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0901 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0902 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51609030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0903 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0904 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51609060 with h5 | h5
          · rcases Nat.lt_or_ge b 51609050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0905 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0906 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0907 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51609100 with h9 | h9
        · rcases Nat.lt_or_ge b 51609090 with h8 | h8
          · rcases Nat.lt_or_ge b 51609080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0908 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0909 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0910 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51609120 with h11 | h11
          · rcases Nat.lt_or_ge b 51609110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0911 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0912 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0913 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51609190 with h18 | h18
      · rcases Nat.lt_or_ge b 51609160 with h15 | h15
        · rcases Nat.lt_or_ge b 51609150 with h14 | h14
          · rcases Nat.lt_or_ge b 51609140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0914 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0915 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0916 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51609180 with h17 | h17
          · rcases Nat.lt_or_ge b 51609170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0917 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0918 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0919 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51609220 with h21 | h21
        · rcases Nat.lt_or_ge b 51609210 with h20 | h20
          · rcases Nat.lt_or_ge b 51609200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0920 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0921 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0922 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51609240 with h23 | h23
          · rcases Nat.lt_or_ge b 51609230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0923 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0924 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0925 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51609380 with h37 | h37
    · rcases Nat.lt_or_ge b 51609320 with h31 | h31
      · rcases Nat.lt_or_ge b 51609290 with h28 | h28
        · rcases Nat.lt_or_ge b 51609270 with h26 | h26
          · rcases Nat.lt_or_ge b 51609260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0926 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0927 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51609280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0928 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0929 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51609310 with h30 | h30
          · rcases Nat.lt_or_ge b 51609300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0930 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0931 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0932 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51609350 with h34 | h34
        · rcases Nat.lt_or_ge b 51609340 with h33 | h33
          · rcases Nat.lt_or_ge b 51609330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0933 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0934 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0935 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51609370 with h36 | h36
          · rcases Nat.lt_or_ge b 51609360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0936 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0937 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0938 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51609440 with h43 | h43
      · rcases Nat.lt_or_ge b 51609410 with h40 | h40
        · rcases Nat.lt_or_ge b 51609400 with h39 | h39
          · rcases Nat.lt_or_ge b 51609390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0939 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0940 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0941 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51609430 with h42 | h42
          · rcases Nat.lt_or_ge b 51609420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0942 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0943 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0944 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51609470 with h46 | h46
        · rcases Nat.lt_or_ge b 51609460 with h45 | h45
          · rcases Nat.lt_or_ge b 51609450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0945 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0946 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0947 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51609490 with h48 | h48
          · rcases Nat.lt_or_ge b 51609480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0948 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0949 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0950 b hb (by omega) (by omega)
