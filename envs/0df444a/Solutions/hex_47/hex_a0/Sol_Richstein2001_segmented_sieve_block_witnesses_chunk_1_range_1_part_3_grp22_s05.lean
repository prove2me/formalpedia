-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_s05
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-16T17:58:35.004498+00:00
-- url     : https://prove2.me/submissions/c689be82-ba86-4a29-baab-b7cc0909243e

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_53.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0101
import Theorems.hex_0c.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0102
import Theorems.hex_1d.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0103
import Theorems.hex_64.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0104
import Theorems.hex_0e.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0105
import Theorems.hex_1e.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0106
import Theorems.hex_6b.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0107
import Theorems.hex_f2.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0108
import Theorems.hex_b1.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0109
import Theorems.hex_70.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0110
import Theorems.hex_16.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0111
import Theorems.hex_5a.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0112
import Theorems.hex_45.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0113
import Theorems.hex_0a.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0114
import Theorems.hex_6f.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0115
import Theorems.hex_88.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0116
import Theorems.hex_a5.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0117
import Theorems.hex_a4.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0118
import Theorems.hex_f3.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0119
import Theorems.hex_53.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0120
import Theorems.hex_14.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0121
import Theorems.hex_f5.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0122
import Theorems.hex_e9.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0123
import Theorems.hex_3f.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0124
import Theorems.hex_57.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0125

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_s05` (blocks [52842000, 52842500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52842000 <= b) (hhi : b < 52842500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52842260 with h12 | h12
  · rcases Nat.lt_or_ge b 52842140 with h6 | h6
    · rcases Nat.lt_or_ge b 52842080 with h3 | h3
      · rcases Nat.lt_or_ge b 52842040 with h1 | h1
        · rcases Nat.lt_or_ge b 52842020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0101 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0102 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52842060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0103 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0104 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52842120 with h5 | h5
        · rcases Nat.lt_or_ge b 52842100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0105 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0106 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0107 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52842200 with h9 | h9
      · rcases Nat.lt_or_ge b 52842180 with h8 | h8
        · rcases Nat.lt_or_ge b 52842160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0108 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0109 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0110 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52842240 with h11 | h11
        · rcases Nat.lt_or_ge b 52842220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0111 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0112 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0113 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52842380 with h18 | h18
    · rcases Nat.lt_or_ge b 52842320 with h15 | h15
      · rcases Nat.lt_or_ge b 52842300 with h14 | h14
        · rcases Nat.lt_or_ge b 52842280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0114 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0115 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0116 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52842360 with h17 | h17
        · rcases Nat.lt_or_ge b 52842340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0117 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0118 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0119 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52842440 with h21 | h21
      · rcases Nat.lt_or_ge b 52842420 with h20 | h20
        · rcases Nat.lt_or_ge b 52842400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0120 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0121 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0122 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52842480 with h23 | h23
        · rcases Nat.lt_or_ge b 52842460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0123 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0124 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0125 b hb (by omega) (by omega)
