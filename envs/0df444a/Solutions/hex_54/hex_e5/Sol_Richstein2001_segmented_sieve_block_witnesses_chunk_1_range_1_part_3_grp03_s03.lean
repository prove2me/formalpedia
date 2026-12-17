-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_s03
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-17T05:03:23.65905+00:00
-- url     : https://prove2.me/submissions/bcc3c205-3668-4f42-958b-404383a325b7

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_c7.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0051
import Theorems.hex_f8.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0052
import Theorems.hex_72.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0053
import Theorems.hex_fa.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0054
import Theorems.hex_ee.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0055
import Theorems.hex_c8.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0056
import Theorems.hex_bc.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0057
import Theorems.hex_dd.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0058
import Theorems.hex_29.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0059
import Theorems.hex_d8.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0060
import Theorems.hex_23.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0061
import Theorems.hex_99.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0062
import Theorems.hex_ba.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0063
import Theorems.hex_01.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0064
import Theorems.hex_c0.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0065
import Theorems.hex_6b.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0066
import Theorems.hex_28.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0067
import Theorems.hex_3d.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0068
import Theorems.hex_cd.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0069
import Theorems.hex_ae.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0070
import Theorems.hex_a4.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0071
import Theorems.hex_ad.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0072
import Theorems.hex_0b.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0073
import Theorems.hex_e8.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0074
import Theorems.hex_24.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0075

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_s03` (blocks [52081000, 52081500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52081000 <= b) (hhi : b < 52081500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52081260 with h12 | h12
  · rcases Nat.lt_or_ge b 52081140 with h6 | h6
    · rcases Nat.lt_or_ge b 52081080 with h3 | h3
      · rcases Nat.lt_or_ge b 52081040 with h1 | h1
        · rcases Nat.lt_or_ge b 52081020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0051 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0052 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52081060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0053 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0054 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52081120 with h5 | h5
        · rcases Nat.lt_or_ge b 52081100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0055 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0056 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0057 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52081200 with h9 | h9
      · rcases Nat.lt_or_ge b 52081180 with h8 | h8
        · rcases Nat.lt_or_ge b 52081160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0058 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0059 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0060 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52081240 with h11 | h11
        · rcases Nat.lt_or_ge b 52081220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0061 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0062 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0063 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52081380 with h18 | h18
    · rcases Nat.lt_or_ge b 52081320 with h15 | h15
      · rcases Nat.lt_or_ge b 52081300 with h14 | h14
        · rcases Nat.lt_or_ge b 52081280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0064 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0065 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0066 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52081360 with h17 | h17
        · rcases Nat.lt_or_ge b 52081340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0067 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0068 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0069 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52081440 with h21 | h21
      · rcases Nat.lt_or_ge b 52081420 with h20 | h20
        · rcases Nat.lt_or_ge b 52081400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0070 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0071 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0072 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52081480 with h23 | h23
        · rcases Nat.lt_or_ge b 52081460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0073 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0074 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp03_k0075 b hb (by omega) (by omega)
