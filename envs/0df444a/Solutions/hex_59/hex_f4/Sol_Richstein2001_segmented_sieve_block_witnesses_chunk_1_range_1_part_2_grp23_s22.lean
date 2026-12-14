-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_s22
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-14T18:45:31.59739+00:00
-- url     : https://prove2.me/submissions/0ca19742-49b5-4da3-887b-5870c50c81e2

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_b0.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1051
import Theorems.hex_7f.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1052
import Theorems.hex_0c.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1053
import Theorems.hex_25.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1054
import Theorems.hex_36.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1055
import Theorems.hex_ee.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1056
import Theorems.hex_03.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1057
import Theorems.hex_2a.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1058
import Theorems.hex_75.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1059
import Theorems.hex_c6.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1060
import Theorems.hex_d6.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1061
import Theorems.hex_59.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1062
import Theorems.hex_49.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1063
import Theorems.hex_53.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1064
import Theorems.hex_02.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1065
import Theorems.hex_3b.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1066
import Theorems.hex_85.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1067
import Theorems.hex_36.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1068
import Theorems.hex_9b.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1069
import Theorems.hex_a6.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1070
import Theorems.hex_da.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1071
import Theorems.hex_98.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1072
import Theorems.hex_5a.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1073
import Theorems.hex_66.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1074
import Theorems.hex_49.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1075
import Theorems.hex_26.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1076
import Theorems.hex_ef.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1077
import Theorems.hex_45.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1078
import Theorems.hex_d1.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1079
import Theorems.hex_94.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1080
import Theorems.hex_07.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1081
import Theorems.hex_74.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1082
import Theorems.hex_20.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1083
import Theorems.hex_52.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1084
import Theorems.hex_ad.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1085
import Theorems.hex_f4.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1086
import Theorems.hex_a8.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1087
import Theorems.hex_75.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1088
import Theorems.hex_8d.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1089
import Theorems.hex_50.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1090
import Theorems.hex_7c.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1091
import Theorems.hex_84.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1092
import Theorems.hex_b9.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1093
import Theorems.hex_90.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1094
import Theorems.hex_87.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1095
import Theorems.hex_ab.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1096
import Theorems.hex_95.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1097
import Theorems.hex_b3.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1098
import Theorems.hex_86.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1099
import Theorems.hex_76.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1100

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_s22` (blocks [51890500, 51891000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51890500 <= b) (hhi : b < 51891000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51890750 with h24 | h24
  · rcases Nat.lt_or_ge b 51890630 with h12 | h12
    · rcases Nat.lt_or_ge b 51890570 with h6 | h6
      · rcases Nat.lt_or_ge b 51890540 with h3 | h3
        · rcases Nat.lt_or_ge b 51890520 with h1 | h1
          · rcases Nat.lt_or_ge b 51890510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1051 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1052 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51890530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1053 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1054 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51890560 with h5 | h5
          · rcases Nat.lt_or_ge b 51890550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1055 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1056 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1057 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51890600 with h9 | h9
        · rcases Nat.lt_or_ge b 51890590 with h8 | h8
          · rcases Nat.lt_or_ge b 51890580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1058 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1059 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1060 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51890620 with h11 | h11
          · rcases Nat.lt_or_ge b 51890610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1061 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1062 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1063 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51890690 with h18 | h18
      · rcases Nat.lt_or_ge b 51890660 with h15 | h15
        · rcases Nat.lt_or_ge b 51890650 with h14 | h14
          · rcases Nat.lt_or_ge b 51890640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1064 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1065 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1066 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51890680 with h17 | h17
          · rcases Nat.lt_or_ge b 51890670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1067 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1068 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1069 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51890720 with h21 | h21
        · rcases Nat.lt_or_ge b 51890710 with h20 | h20
          · rcases Nat.lt_or_ge b 51890700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1070 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1071 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1072 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51890740 with h23 | h23
          · rcases Nat.lt_or_ge b 51890730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1073 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1074 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1075 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51890880 with h37 | h37
    · rcases Nat.lt_or_ge b 51890820 with h31 | h31
      · rcases Nat.lt_or_ge b 51890790 with h28 | h28
        · rcases Nat.lt_or_ge b 51890770 with h26 | h26
          · rcases Nat.lt_or_ge b 51890760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1076 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1077 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51890780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1078 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1079 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51890810 with h30 | h30
          · rcases Nat.lt_or_ge b 51890800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1080 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1081 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1082 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51890850 with h34 | h34
        · rcases Nat.lt_or_ge b 51890840 with h33 | h33
          · rcases Nat.lt_or_ge b 51890830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1083 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1084 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1085 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51890870 with h36 | h36
          · rcases Nat.lt_or_ge b 51890860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1086 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1087 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1088 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51890940 with h43 | h43
      · rcases Nat.lt_or_ge b 51890910 with h40 | h40
        · rcases Nat.lt_or_ge b 51890900 with h39 | h39
          · rcases Nat.lt_or_ge b 51890890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1089 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1090 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1091 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51890930 with h42 | h42
          · rcases Nat.lt_or_ge b 51890920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1092 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1093 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1094 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51890970 with h46 | h46
        · rcases Nat.lt_or_ge b 51890960 with h45 | h45
          · rcases Nat.lt_or_ge b 51890950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1095 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1096 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1097 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51890990 with h48 | h48
          · rcases Nat.lt_or_ge b 51890980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1098 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1099 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1100 b hb (by omega) (by omega)
