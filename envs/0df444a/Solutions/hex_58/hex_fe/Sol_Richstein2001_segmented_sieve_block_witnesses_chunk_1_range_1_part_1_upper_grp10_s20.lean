-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_s20
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-04T15:22:29.412735+00:00
-- url     : https://prove2.me/submissions/08b8a48b-8683-4cbb-aa20-8d0e50f5c2c5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_bd.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0951
import Theorems.hex_b8.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0952
import Theorems.hex_98.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0953
import Theorems.hex_9b.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0954
import Theorems.hex_a9.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0955
import Theorems.hex_83.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0956
import Theorems.hex_38.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0957
import Theorems.hex_18.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0958
import Theorems.hex_df.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0959
import Theorems.hex_91.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0960
import Theorems.hex_bc.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0961
import Theorems.hex_44.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0962
import Theorems.hex_f2.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0963
import Theorems.hex_38.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0964
import Theorems.hex_6c.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0965
import Theorems.hex_26.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0966
import Theorems.hex_96.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0967
import Theorems.hex_11.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0968
import Theorems.hex_88.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0969
import Theorems.hex_c3.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0970
import Theorems.hex_b4.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0971
import Theorems.hex_e3.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0972
import Theorems.hex_64.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0973
import Theorems.hex_da.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0974
import Theorems.hex_4e.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0975
import Theorems.hex_dd.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0976
import Theorems.hex_ab.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0977
import Theorems.hex_f8.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0978
import Theorems.hex_62.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0979
import Theorems.hex_5f.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0980
import Theorems.hex_0e.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0981
import Theorems.hex_94.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0982
import Theorems.hex_98.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0983
import Theorems.hex_8b.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0984
import Theorems.hex_57.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0985
import Theorems.hex_3e.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0986
import Theorems.hex_e8.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0987
import Theorems.hex_26.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0988
import Theorems.hex_4e.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0989
import Theorems.hex_3e.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0990
import Theorems.hex_73.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0991
import Theorems.hex_e8.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0992
import Theorems.hex_5b.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0993
import Theorems.hex_0c.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0994
import Theorems.hex_fe.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0995
import Theorems.hex_6b.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0996
import Theorems.hex_29.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0997
import Theorems.hex_2e.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0998
import Theorems.hex_8d.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0999
import Theorems.hex_0a.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1000

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_s20` (blocks [50465000, 50465500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50465000 <= b) (hhi : b < 50465500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50465250 with h24 | h24
  · rcases Nat.lt_or_ge b 50465130 with h12 | h12
    · rcases Nat.lt_or_ge b 50465070 with h6 | h6
      · rcases Nat.lt_or_ge b 50465040 with h3 | h3
        · rcases Nat.lt_or_ge b 50465020 with h1 | h1
          · rcases Nat.lt_or_ge b 50465010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0951 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0952 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50465030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0953 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0954 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50465060 with h5 | h5
          · rcases Nat.lt_or_ge b 50465050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0955 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0956 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0957 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50465100 with h9 | h9
        · rcases Nat.lt_or_ge b 50465090 with h8 | h8
          · rcases Nat.lt_or_ge b 50465080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0958 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0959 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0960 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50465120 with h11 | h11
          · rcases Nat.lt_or_ge b 50465110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0961 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0962 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0963 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50465190 with h18 | h18
      · rcases Nat.lt_or_ge b 50465160 with h15 | h15
        · rcases Nat.lt_or_ge b 50465150 with h14 | h14
          · rcases Nat.lt_or_ge b 50465140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0964 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0965 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0966 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50465180 with h17 | h17
          · rcases Nat.lt_or_ge b 50465170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0967 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0968 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0969 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50465220 with h21 | h21
        · rcases Nat.lt_or_ge b 50465210 with h20 | h20
          · rcases Nat.lt_or_ge b 50465200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0970 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0971 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0972 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50465240 with h23 | h23
          · rcases Nat.lt_or_ge b 50465230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0973 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0974 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0975 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50465380 with h37 | h37
    · rcases Nat.lt_or_ge b 50465320 with h31 | h31
      · rcases Nat.lt_or_ge b 50465290 with h28 | h28
        · rcases Nat.lt_or_ge b 50465270 with h26 | h26
          · rcases Nat.lt_or_ge b 50465260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0976 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0977 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50465280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0978 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0979 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50465310 with h30 | h30
          · rcases Nat.lt_or_ge b 50465300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0980 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0981 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0982 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50465350 with h34 | h34
        · rcases Nat.lt_or_ge b 50465340 with h33 | h33
          · rcases Nat.lt_or_ge b 50465330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0983 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0984 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0985 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50465370 with h36 | h36
          · rcases Nat.lt_or_ge b 50465360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0986 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0987 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0988 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50465440 with h43 | h43
      · rcases Nat.lt_or_ge b 50465410 with h40 | h40
        · rcases Nat.lt_or_ge b 50465400 with h39 | h39
          · rcases Nat.lt_or_ge b 50465390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0989 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0990 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0991 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50465430 with h42 | h42
          · rcases Nat.lt_or_ge b 50465420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0992 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0993 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0994 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50465470 with h46 | h46
        · rcases Nat.lt_or_ge b 50465460 with h45 | h45
          · rcases Nat.lt_or_ge b 50465450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0995 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0996 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0997 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50465490 with h48 | h48
          · rcases Nat.lt_or_ge b 50465480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0998 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k0999 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1000 b hb (by omega) (by omega)
