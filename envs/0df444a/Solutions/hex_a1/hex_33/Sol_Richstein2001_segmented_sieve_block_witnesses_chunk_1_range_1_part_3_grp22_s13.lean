-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_s13
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-16T13:20:11.769174+00:00
-- url     : https://prove2.me/submissions/4a39a19d-32dd-4442-8e43-f24428837558

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_87.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0301
import Theorems.hex_33.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0302
import Theorems.hex_4c.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0303
import Theorems.hex_a3.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0304
import Theorems.hex_e1.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0305
import Theorems.hex_99.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0306
import Theorems.hex_42.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0307
import Theorems.hex_97.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0308
import Theorems.hex_af.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0309
import Theorems.hex_35.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0310
import Theorems.hex_c5.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0311
import Theorems.hex_c4.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0312
import Theorems.hex_d2.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0313
import Theorems.hex_3a.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0314
import Theorems.hex_74.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0315
import Theorems.hex_9c.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0316
import Theorems.hex_7c.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0317
import Theorems.hex_52.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0318
import Theorems.hex_53.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0319
import Theorems.hex_de.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0320
import Theorems.hex_dc.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0321
import Theorems.hex_c7.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0322
import Theorems.hex_2e.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0323
import Theorems.hex_dc.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0324
import Theorems.hex_a6.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0325

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_s13` (blocks [52846000, 52846500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52846000 <= b) (hhi : b < 52846500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52846260 with h12 | h12
  · rcases Nat.lt_or_ge b 52846140 with h6 | h6
    · rcases Nat.lt_or_ge b 52846080 with h3 | h3
      · rcases Nat.lt_or_ge b 52846040 with h1 | h1
        · rcases Nat.lt_or_ge b 52846020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0301 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0302 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52846060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0303 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0304 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52846120 with h5 | h5
        · rcases Nat.lt_or_ge b 52846100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0305 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0306 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0307 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52846200 with h9 | h9
      · rcases Nat.lt_or_ge b 52846180 with h8 | h8
        · rcases Nat.lt_or_ge b 52846160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0308 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0309 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0310 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52846240 with h11 | h11
        · rcases Nat.lt_or_ge b 52846220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0311 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0312 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0313 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52846380 with h18 | h18
    · rcases Nat.lt_or_ge b 52846320 with h15 | h15
      · rcases Nat.lt_or_ge b 52846300 with h14 | h14
        · rcases Nat.lt_or_ge b 52846280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0314 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0315 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0316 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52846360 with h17 | h17
        · rcases Nat.lt_or_ge b 52846340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0317 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0318 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0319 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52846440 with h21 | h21
      · rcases Nat.lt_or_ge b 52846420 with h20 | h20
        · rcases Nat.lt_or_ge b 52846400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0320 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0321 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0322 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52846480 with h23 | h23
        · rcases Nat.lt_or_ge b 52846460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0323 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0324 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0325 b hb (by omega) (by omega)
