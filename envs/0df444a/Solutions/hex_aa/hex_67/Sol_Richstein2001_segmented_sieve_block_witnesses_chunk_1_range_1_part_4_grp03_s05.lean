-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s05
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T23:37:54.252387+00:00
-- url     : https://prove2.me/submissions/6aabe007-c524-4196-8712-7e026f7070c9

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_fc.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0101
import Theorems.hex_32.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0102
import Theorems.hex_b7.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0103
import Theorems.hex_b0.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0104
import Theorems.hex_5a.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0105
import Theorems.hex_dd.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0106
import Theorems.hex_aa.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0107
import Theorems.hex_03.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0108
import Theorems.hex_a1.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0109
import Theorems.hex_61.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0110
import Theorems.hex_2e.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0111
import Theorems.hex_5e.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0112
import Theorems.hex_40.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0113
import Theorems.hex_99.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0114
import Theorems.hex_2d.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0115
import Theorems.hex_41.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0116
import Theorems.hex_38.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0117
import Theorems.hex_fd.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0118
import Theorems.hex_bc.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0119
import Theorems.hex_2d.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0120
import Theorems.hex_d4.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0121
import Theorems.hex_05.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0122
import Theorems.hex_7c.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0123
import Theorems.hex_cc.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0124
import Theorems.hex_61.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0125

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s05` (blocks [53082000, 53082500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 53082000 <= b) (hhi : b < 53082500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 53082260 with h12 | h12
  · rcases Nat.lt_or_ge b 53082140 with h6 | h6
    · rcases Nat.lt_or_ge b 53082080 with h3 | h3
      · rcases Nat.lt_or_ge b 53082040 with h1 | h1
        · rcases Nat.lt_or_ge b 53082020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0101 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0102 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 53082060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0103 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0104 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53082120 with h5 | h5
        · rcases Nat.lt_or_ge b 53082100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0105 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0106 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0107 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53082200 with h9 | h9
      · rcases Nat.lt_or_ge b 53082180 with h8 | h8
        · rcases Nat.lt_or_ge b 53082160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0108 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0109 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0110 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53082240 with h11 | h11
        · rcases Nat.lt_or_ge b 53082220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0111 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0112 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0113 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 53082380 with h18 | h18
    · rcases Nat.lt_or_ge b 53082320 with h15 | h15
      · rcases Nat.lt_or_ge b 53082300 with h14 | h14
        · rcases Nat.lt_or_ge b 53082280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0114 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0115 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0116 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53082360 with h17 | h17
        · rcases Nat.lt_or_ge b 53082340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0117 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0118 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0119 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53082440 with h21 | h21
      · rcases Nat.lt_or_ge b 53082420 with h20 | h20
        · rcases Nat.lt_or_ge b 53082400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0120 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0121 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0122 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53082480 with h23 | h23
        · rcases Nat.lt_or_ge b 53082460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0123 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0124 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0125 b hb (by omega) (by omega)
