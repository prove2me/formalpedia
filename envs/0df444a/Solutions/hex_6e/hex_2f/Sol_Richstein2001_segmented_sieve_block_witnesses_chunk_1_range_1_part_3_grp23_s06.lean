-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_s06
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-16T02:38:35.911377+00:00
-- url     : https://prove2.me/submissions/e82f8630-1f9d-472b-a260-30813aa6dae5

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_5e.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0126
import Theorems.hex_3d.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0127
import Theorems.hex_22.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0128
import Theorems.hex_ca.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0129
import Theorems.hex_b7.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0130
import Theorems.hex_f2.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0131
import Theorems.hex_90.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0132
import Theorems.hex_c0.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0133
import Theorems.hex_bd.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0134
import Theorems.hex_4f.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0135
import Theorems.hex_e7.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0136
import Theorems.hex_01.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0137
import Theorems.hex_04.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0138
import Theorems.hex_1a.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0139
import Theorems.hex_cb.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0140
import Theorems.hex_5d.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0141
import Theorems.hex_5d.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0142
import Theorems.hex_90.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0143
import Theorems.hex_8a.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0144
import Theorems.hex_eb.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0145
import Theorems.hex_b4.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0146
import Theorems.hex_25.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0147
import Theorems.hex_e5.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0148
import Theorems.hex_43.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0149
import Theorems.hex_63.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0150

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_s06` (blocks [52882500, 52883000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52882500 <= b) (hhi : b < 52883000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52882760 with h12 | h12
  · rcases Nat.lt_or_ge b 52882640 with h6 | h6
    · rcases Nat.lt_or_ge b 52882580 with h3 | h3
      · rcases Nat.lt_or_ge b 52882540 with h1 | h1
        · rcases Nat.lt_or_ge b 52882520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0126 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0127 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52882560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0128 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0129 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52882620 with h5 | h5
        · rcases Nat.lt_or_ge b 52882600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0130 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0131 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0132 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52882700 with h9 | h9
      · rcases Nat.lt_or_ge b 52882680 with h8 | h8
        · rcases Nat.lt_or_ge b 52882660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0133 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0134 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0135 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52882740 with h11 | h11
        · rcases Nat.lt_or_ge b 52882720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0136 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0137 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0138 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52882880 with h18 | h18
    · rcases Nat.lt_or_ge b 52882820 with h15 | h15
      · rcases Nat.lt_or_ge b 52882800 with h14 | h14
        · rcases Nat.lt_or_ge b 52882780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0139 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0140 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0141 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52882860 with h17 | h17
        · rcases Nat.lt_or_ge b 52882840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0142 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0143 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0144 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52882940 with h21 | h21
      · rcases Nat.lt_or_ge b 52882920 with h20 | h20
        · rcases Nat.lt_or_ge b 52882900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0145 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0146 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0147 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52882980 with h23 | h23
        · rcases Nat.lt_or_ge b 52882960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0148 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0149 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k0150 b hb (by omega) (by omega)
