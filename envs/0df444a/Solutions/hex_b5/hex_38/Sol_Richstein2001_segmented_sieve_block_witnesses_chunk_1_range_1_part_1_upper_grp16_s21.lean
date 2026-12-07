-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_s21
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-07T06:03:53.214969+00:00
-- url     : https://prove2.me/submissions/53444861-4922-4f03-833f-9c696c60f1df

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_31.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1001
import Theorems.hex_8b.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1002
import Theorems.hex_d2.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1003
import Theorems.hex_21.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1004
import Theorems.hex_d4.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1005
import Theorems.hex_28.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1006
import Theorems.hex_99.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1007
import Theorems.hex_88.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1008
import Theorems.hex_f8.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1009
import Theorems.hex_4f.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1010
import Theorems.hex_40.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1011
import Theorems.hex_9d.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1012
import Theorems.hex_72.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1013
import Theorems.hex_08.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1014
import Theorems.hex_4f.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1015
import Theorems.hex_33.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1016
import Theorems.hex_d9.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1017
import Theorems.hex_10.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1018
import Theorems.hex_fe.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1019
import Theorems.hex_3e.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1020
import Theorems.hex_7e.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1021
import Theorems.hex_c8.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1022
import Theorems.hex_8b.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1023
import Theorems.hex_08.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1024
import Theorems.hex_1e.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1025
import Theorems.hex_dd.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1026
import Theorems.hex_a2.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1027
import Theorems.hex_69.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1028
import Theorems.hex_c2.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1029
import Theorems.hex_55.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1030
import Theorems.hex_1b.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1031
import Theorems.hex_a2.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1032
import Theorems.hex_31.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1033
import Theorems.hex_e8.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1034
import Theorems.hex_7b.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1035
import Theorems.hex_12.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1036
import Theorems.hex_59.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1037
import Theorems.hex_2d.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1038
import Theorems.hex_e1.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1039
import Theorems.hex_9b.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1040
import Theorems.hex_c3.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1041
import Theorems.hex_2b.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1042
import Theorems.hex_3a.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1043
import Theorems.hex_78.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1044
import Theorems.hex_59.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1045
import Theorems.hex_01.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1046
import Theorems.hex_fb.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1047
import Theorems.hex_99.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1048
import Theorems.hex_de.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1049
import Theorems.hex_04.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1050

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_s21` (blocks [50762500, 50763000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50762500 <= b) (hhi : b < 50763000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50762750 with h24 | h24
  · rcases Nat.lt_or_ge b 50762630 with h12 | h12
    · rcases Nat.lt_or_ge b 50762570 with h6 | h6
      · rcases Nat.lt_or_ge b 50762540 with h3 | h3
        · rcases Nat.lt_or_ge b 50762520 with h1 | h1
          · rcases Nat.lt_or_ge b 50762510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1001 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1002 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50762530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1003 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1004 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50762560 with h5 | h5
          · rcases Nat.lt_or_ge b 50762550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1005 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1006 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1007 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50762600 with h9 | h9
        · rcases Nat.lt_or_ge b 50762590 with h8 | h8
          · rcases Nat.lt_or_ge b 50762580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1008 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1009 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1010 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50762620 with h11 | h11
          · rcases Nat.lt_or_ge b 50762610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1011 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1012 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1013 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50762690 with h18 | h18
      · rcases Nat.lt_or_ge b 50762660 with h15 | h15
        · rcases Nat.lt_or_ge b 50762650 with h14 | h14
          · rcases Nat.lt_or_ge b 50762640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1014 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1015 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1016 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50762680 with h17 | h17
          · rcases Nat.lt_or_ge b 50762670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1017 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1018 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1019 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50762720 with h21 | h21
        · rcases Nat.lt_or_ge b 50762710 with h20 | h20
          · rcases Nat.lt_or_ge b 50762700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1020 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1021 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1022 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50762740 with h23 | h23
          · rcases Nat.lt_or_ge b 50762730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1023 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1024 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1025 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50762880 with h37 | h37
    · rcases Nat.lt_or_ge b 50762820 with h31 | h31
      · rcases Nat.lt_or_ge b 50762790 with h28 | h28
        · rcases Nat.lt_or_ge b 50762770 with h26 | h26
          · rcases Nat.lt_or_ge b 50762760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1026 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1027 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50762780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1028 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1029 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50762810 with h30 | h30
          · rcases Nat.lt_or_ge b 50762800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1030 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1031 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1032 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50762850 with h34 | h34
        · rcases Nat.lt_or_ge b 50762840 with h33 | h33
          · rcases Nat.lt_or_ge b 50762830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1033 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1034 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1035 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50762870 with h36 | h36
          · rcases Nat.lt_or_ge b 50762860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1036 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1037 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1038 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50762940 with h43 | h43
      · rcases Nat.lt_or_ge b 50762910 with h40 | h40
        · rcases Nat.lt_or_ge b 50762900 with h39 | h39
          · rcases Nat.lt_or_ge b 50762890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1039 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1040 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1041 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50762930 with h42 | h42
          · rcases Nat.lt_or_ge b 50762920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1042 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1043 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1044 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50762970 with h46 | h46
        · rcases Nat.lt_or_ge b 50762960 with h45 | h45
          · rcases Nat.lt_or_ge b 50762950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1045 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1046 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1047 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50762990 with h48 | h48
          · rcases Nat.lt_or_ge b 50762980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1048 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1049 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k1050 b hb (by omega) (by omega)
