-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_s22
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-13T16:17:58.048074+00:00
-- url     : https://prove2.me/submissions/a1092d9c-07ab-4da4-9d8f-4cca31aaa82e

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_38.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1051
import Theorems.hex_ca.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1052
import Theorems.hex_d1.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1053
import Theorems.hex_25.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1054
import Theorems.hex_ef.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1055
import Theorems.hex_4e.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1056
import Theorems.hex_73.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1057
import Theorems.hex_3a.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1058
import Theorems.hex_9f.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1059
import Theorems.hex_e5.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1060
import Theorems.hex_64.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1061
import Theorems.hex_48.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1062
import Theorems.hex_2c.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1063
import Theorems.hex_e1.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1064
import Theorems.hex_1e.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1065
import Theorems.hex_9d.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1066
import Theorems.hex_78.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1067
import Theorems.hex_25.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1068
import Theorems.hex_ca.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1069
import Theorems.hex_1d.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1070
import Theorems.hex_7f.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1071
import Theorems.hex_ab.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1072
import Theorems.hex_5f.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1073
import Theorems.hex_70.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1074
import Theorems.hex_6f.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1075
import Theorems.hex_14.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1076
import Theorems.hex_0d.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1077
import Theorems.hex_c3.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1078
import Theorems.hex_45.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1079
import Theorems.hex_05.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1080
import Theorems.hex_ec.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1081
import Theorems.hex_6f.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1082
import Theorems.hex_61.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1083
import Theorems.hex_6d.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1084
import Theorems.hex_4a.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1085
import Theorems.hex_12.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1086
import Theorems.hex_06.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1087
import Theorems.hex_fe.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1088
import Theorems.hex_55.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1089
import Theorems.hex_eb.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1090
import Theorems.hex_8b.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1091
import Theorems.hex_a9.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1092
import Theorems.hex_9e.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1093
import Theorems.hex_9a.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1094
import Theorems.hex_54.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1095
import Theorems.hex_de.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1096
import Theorems.hex_a1.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1097
import Theorems.hex_d9.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1098
import Theorems.hex_4b.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1099
import Theorems.hex_b4.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1100

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_s22` (blocks [51650500, 51651000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51650500 <= b) (hhi : b < 51651000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51650750 with h24 | h24
  · rcases Nat.lt_or_ge b 51650630 with h12 | h12
    · rcases Nat.lt_or_ge b 51650570 with h6 | h6
      · rcases Nat.lt_or_ge b 51650540 with h3 | h3
        · rcases Nat.lt_or_ge b 51650520 with h1 | h1
          · rcases Nat.lt_or_ge b 51650510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1051 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1052 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51650530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1053 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1054 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51650560 with h5 | h5
          · rcases Nat.lt_or_ge b 51650550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1055 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1056 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1057 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51650600 with h9 | h9
        · rcases Nat.lt_or_ge b 51650590 with h8 | h8
          · rcases Nat.lt_or_ge b 51650580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1058 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1059 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1060 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51650620 with h11 | h11
          · rcases Nat.lt_or_ge b 51650610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1061 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1062 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1063 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51650690 with h18 | h18
      · rcases Nat.lt_or_ge b 51650660 with h15 | h15
        · rcases Nat.lt_or_ge b 51650650 with h14 | h14
          · rcases Nat.lt_or_ge b 51650640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1064 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1065 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1066 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51650680 with h17 | h17
          · rcases Nat.lt_or_ge b 51650670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1067 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1068 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1069 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51650720 with h21 | h21
        · rcases Nat.lt_or_ge b 51650710 with h20 | h20
          · rcases Nat.lt_or_ge b 51650700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1070 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1071 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1072 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51650740 with h23 | h23
          · rcases Nat.lt_or_ge b 51650730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1073 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1074 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1075 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51650880 with h37 | h37
    · rcases Nat.lt_or_ge b 51650820 with h31 | h31
      · rcases Nat.lt_or_ge b 51650790 with h28 | h28
        · rcases Nat.lt_or_ge b 51650770 with h26 | h26
          · rcases Nat.lt_or_ge b 51650760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1076 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1077 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51650780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1078 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1079 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51650810 with h30 | h30
          · rcases Nat.lt_or_ge b 51650800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1080 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1081 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1082 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51650850 with h34 | h34
        · rcases Nat.lt_or_ge b 51650840 with h33 | h33
          · rcases Nat.lt_or_ge b 51650830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1083 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1084 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1085 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51650870 with h36 | h36
          · rcases Nat.lt_or_ge b 51650860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1086 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1087 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1088 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51650940 with h43 | h43
      · rcases Nat.lt_or_ge b 51650910 with h40 | h40
        · rcases Nat.lt_or_ge b 51650900 with h39 | h39
          · rcases Nat.lt_or_ge b 51650890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1089 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1090 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1091 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51650930 with h42 | h42
          · rcases Nat.lt_or_ge b 51650920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1092 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1093 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1094 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51650970 with h46 | h46
        · rcases Nat.lt_or_ge b 51650960 with h45 | h45
          · rcases Nat.lt_or_ge b 51650950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1095 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1096 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1097 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51650990 with h48 | h48
          · rcases Nat.lt_or_ge b 51650980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1098 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1099 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1100 b hb (by omega) (by omega)
