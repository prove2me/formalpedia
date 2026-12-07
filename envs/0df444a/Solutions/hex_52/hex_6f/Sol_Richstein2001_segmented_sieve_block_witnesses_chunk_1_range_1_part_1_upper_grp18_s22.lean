-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_s22
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-07T04:35:22.213505+00:00
-- url     : https://prove2.me/submissions/fb4b70ba-e94b-4151-b0bc-77eac78b4bfa

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_7a.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1051
import Theorems.hex_6b.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1052
import Theorems.hex_0c.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1053
import Theorems.hex_0f.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1054
import Theorems.hex_ce.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1055
import Theorems.hex_83.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1056
import Theorems.hex_5a.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1057
import Theorems.hex_2a.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1058
import Theorems.hex_c0.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1059
import Theorems.hex_99.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1060
import Theorems.hex_6d.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1061
import Theorems.hex_da.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1062
import Theorems.hex_26.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1063
import Theorems.hex_4a.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1064
import Theorems.hex_74.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1065
import Theorems.hex_27.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1066
import Theorems.hex_39.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1067
import Theorems.hex_dd.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1068
import Theorems.hex_df.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1069
import Theorems.hex_a2.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1070
import Theorems.hex_43.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1071
import Theorems.hex_22.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1072
import Theorems.hex_11.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1073
import Theorems.hex_b6.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1074
import Theorems.hex_16.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1075
import Theorems.hex_c0.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1076
import Theorems.hex_45.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1077
import Theorems.hex_7a.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1078
import Theorems.hex_ef.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1079
import Theorems.hex_b0.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1080
import Theorems.hex_8f.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1081
import Theorems.hex_16.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1082
import Theorems.hex_17.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1083
import Theorems.hex_10.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1084
import Theorems.hex_d1.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1085
import Theorems.hex_6f.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1086
import Theorems.hex_51.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1087
import Theorems.hex_69.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1088
import Theorems.hex_ce.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1089
import Theorems.hex_f2.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1090
import Theorems.hex_00.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1091
import Theorems.hex_b2.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1092
import Theorems.hex_07.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1093
import Theorems.hex_fd.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1094
import Theorems.hex_d8.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1095
import Theorems.hex_e4.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1096
import Theorems.hex_4e.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1097
import Theorems.hex_e4.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1098
import Theorems.hex_31.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1099
import Theorems.hex_25.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1100

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_s22` (blocks [50862000, 50862500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50862000 <= b) (hhi : b < 50862500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50862250 with h24 | h24
  · rcases Nat.lt_or_ge b 50862130 with h12 | h12
    · rcases Nat.lt_or_ge b 50862070 with h6 | h6
      · rcases Nat.lt_or_ge b 50862040 with h3 | h3
        · rcases Nat.lt_or_ge b 50862020 with h1 | h1
          · rcases Nat.lt_or_ge b 50862010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1051 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1052 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50862030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1053 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1054 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50862060 with h5 | h5
          · rcases Nat.lt_or_ge b 50862050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1055 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1056 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1057 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50862100 with h9 | h9
        · rcases Nat.lt_or_ge b 50862090 with h8 | h8
          · rcases Nat.lt_or_ge b 50862080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1058 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1059 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1060 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50862120 with h11 | h11
          · rcases Nat.lt_or_ge b 50862110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1061 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1062 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1063 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50862190 with h18 | h18
      · rcases Nat.lt_or_ge b 50862160 with h15 | h15
        · rcases Nat.lt_or_ge b 50862150 with h14 | h14
          · rcases Nat.lt_or_ge b 50862140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1064 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1065 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1066 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50862180 with h17 | h17
          · rcases Nat.lt_or_ge b 50862170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1067 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1068 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1069 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50862220 with h21 | h21
        · rcases Nat.lt_or_ge b 50862210 with h20 | h20
          · rcases Nat.lt_or_ge b 50862200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1070 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1071 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1072 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50862240 with h23 | h23
          · rcases Nat.lt_or_ge b 50862230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1073 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1074 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1075 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50862380 with h37 | h37
    · rcases Nat.lt_or_ge b 50862320 with h31 | h31
      · rcases Nat.lt_or_ge b 50862290 with h28 | h28
        · rcases Nat.lt_or_ge b 50862270 with h26 | h26
          · rcases Nat.lt_or_ge b 50862260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1076 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1077 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50862280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1078 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1079 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50862310 with h30 | h30
          · rcases Nat.lt_or_ge b 50862300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1080 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1081 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1082 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50862350 with h34 | h34
        · rcases Nat.lt_or_ge b 50862340 with h33 | h33
          · rcases Nat.lt_or_ge b 50862330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1083 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1084 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1085 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50862370 with h36 | h36
          · rcases Nat.lt_or_ge b 50862360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1086 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1087 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1088 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50862440 with h43 | h43
      · rcases Nat.lt_or_ge b 50862410 with h40 | h40
        · rcases Nat.lt_or_ge b 50862400 with h39 | h39
          · rcases Nat.lt_or_ge b 50862390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1089 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1090 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1091 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50862430 with h42 | h42
          · rcases Nat.lt_or_ge b 50862420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1092 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1093 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1094 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50862470 with h46 | h46
        · rcases Nat.lt_or_ge b 50862460 with h45 | h45
          · rcases Nat.lt_or_ge b 50862450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1095 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1096 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1097 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50862490 with h48 | h48
          · rcases Nat.lt_or_ge b 50862480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1098 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1099 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k1100 b hb (by omega) (by omega)
