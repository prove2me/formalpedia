-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_s21
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-01T05:46:45.462498+00:00
-- url     : https://prove2.me/submissions/9990992e-5459-424e-9cb8-ad2fc745fbc0

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_f2.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1001
import Theorems.hex_f6.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1002
import Theorems.hex_24.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1003
import Theorems.hex_90.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1004
import Theorems.hex_fc.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1005
import Theorems.hex_34.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1006
import Theorems.hex_c4.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1007
import Theorems.hex_18.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1008
import Theorems.hex_29.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1009
import Theorems.hex_e4.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1010
import Theorems.hex_4a.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1011
import Theorems.hex_2a.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1012
import Theorems.hex_e8.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1013
import Theorems.hex_e6.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1014
import Theorems.hex_5a.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1015
import Theorems.hex_46.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1016
import Theorems.hex_4c.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1017
import Theorems.hex_39.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1018
import Theorems.hex_1d.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1019
import Theorems.hex_67.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1020
import Theorems.hex_dd.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1021
import Theorems.hex_93.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1022
import Theorems.hex_4d.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1023
import Theorems.hex_f6.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1024
import Theorems.hex_28.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1025
import Theorems.hex_51.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1026
import Theorems.hex_36.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1027
import Theorems.hex_b5.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1028
import Theorems.hex_5e.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1029
import Theorems.hex_59.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1030
import Theorems.hex_ab.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1031
import Theorems.hex_c3.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1032
import Theorems.hex_38.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1033
import Theorems.hex_fe.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1034
import Theorems.hex_cb.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1035
import Theorems.hex_54.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1036
import Theorems.hex_00.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1037
import Theorems.hex_d7.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1038
import Theorems.hex_bc.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1039
import Theorems.hex_3a.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1040
import Theorems.hex_43.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1041
import Theorems.hex_b1.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1042
import Theorems.hex_ff.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1043
import Theorems.hex_4c.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1044
import Theorems.hex_5d.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1045
import Theorems.hex_c0.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1046
import Theorems.hex_16.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1047
import Theorems.hex_a3.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1048
import Theorems.hex_d1.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1049
import Theorems.hex_d0.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1050

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_s21` (blocks [50119000, 50119500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50119000 <= b) (hhi : b < 50119500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50119250 with h24 | h24
  · rcases Nat.lt_or_ge b 50119130 with h12 | h12
    · rcases Nat.lt_or_ge b 50119070 with h6 | h6
      · rcases Nat.lt_or_ge b 50119040 with h3 | h3
        · rcases Nat.lt_or_ge b 50119020 with h1 | h1
          · rcases Nat.lt_or_ge b 50119010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1001 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1002 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50119030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1003 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1004 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50119060 with h5 | h5
          · rcases Nat.lt_or_ge b 50119050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1005 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1006 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1007 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50119100 with h9 | h9
        · rcases Nat.lt_or_ge b 50119090 with h8 | h8
          · rcases Nat.lt_or_ge b 50119080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1008 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1009 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1010 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50119120 with h11 | h11
          · rcases Nat.lt_or_ge b 50119110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1011 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1012 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1013 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50119190 with h18 | h18
      · rcases Nat.lt_or_ge b 50119160 with h15 | h15
        · rcases Nat.lt_or_ge b 50119150 with h14 | h14
          · rcases Nat.lt_or_ge b 50119140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1014 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1015 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1016 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50119180 with h17 | h17
          · rcases Nat.lt_or_ge b 50119170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1017 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1018 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1019 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50119220 with h21 | h21
        · rcases Nat.lt_or_ge b 50119210 with h20 | h20
          · rcases Nat.lt_or_ge b 50119200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1020 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1021 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1022 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50119240 with h23 | h23
          · rcases Nat.lt_or_ge b 50119230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1023 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1024 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1025 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50119380 with h37 | h37
    · rcases Nat.lt_or_ge b 50119320 with h31 | h31
      · rcases Nat.lt_or_ge b 50119290 with h28 | h28
        · rcases Nat.lt_or_ge b 50119270 with h26 | h26
          · rcases Nat.lt_or_ge b 50119260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1026 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1027 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50119280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1028 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1029 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50119310 with h30 | h30
          · rcases Nat.lt_or_ge b 50119300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1030 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1031 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1032 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50119350 with h34 | h34
        · rcases Nat.lt_or_ge b 50119340 with h33 | h33
          · rcases Nat.lt_or_ge b 50119330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1033 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1034 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1035 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50119370 with h36 | h36
          · rcases Nat.lt_or_ge b 50119360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1036 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1037 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1038 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50119440 with h43 | h43
      · rcases Nat.lt_or_ge b 50119410 with h40 | h40
        · rcases Nat.lt_or_ge b 50119400 with h39 | h39
          · rcases Nat.lt_or_ge b 50119390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1039 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1040 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1041 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50119430 with h42 | h42
          · rcases Nat.lt_or_ge b 50119420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1042 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1043 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1044 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50119470 with h46 | h46
        · rcases Nat.lt_or_ge b 50119460 with h45 | h45
          · rcases Nat.lt_or_ge b 50119450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1045 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1046 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1047 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50119490 with h48 | h48
          · rcases Nat.lt_or_ge b 50119480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1048 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1049 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k1050 b hb (by omega) (by omega)
