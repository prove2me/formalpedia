-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_s04
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-17T22:20:51.536962+00:00
-- url     : https://prove2.me/submissions/27cde1c6-875b-4a68-bba8-80a7fe6de076

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_c9.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0076
import Theorems.hex_f0.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0077
import Theorems.hex_88.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0078
import Theorems.hex_58.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0079
import Theorems.hex_cb.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0080
import Theorems.hex_a5.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0081
import Theorems.hex_db.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0082
import Theorems.hex_e5.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0083
import Theorems.hex_af.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0084
import Theorems.hex_b0.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0085
import Theorems.hex_78.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0086
import Theorems.hex_44.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0087
import Theorems.hex_ec.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0088
import Theorems.hex_72.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0089
import Theorems.hex_0d.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0090
import Theorems.hex_21.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0091
import Theorems.hex_4c.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0092
import Theorems.hex_7a.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0093
import Theorems.hex_f7.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0094
import Theorems.hex_c4.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0095
import Theorems.hex_d0.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0096
import Theorems.hex_33.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0097
import Theorems.hex_4f.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0098
import Theorems.hex_9b.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0099
import Theorems.hex_45.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0100

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_s04` (blocks [52321500, 52322000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52321500 <= b) (hhi : b < 52322000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52321760 with h12 | h12
  · rcases Nat.lt_or_ge b 52321640 with h6 | h6
    · rcases Nat.lt_or_ge b 52321580 with h3 | h3
      · rcases Nat.lt_or_ge b 52321540 with h1 | h1
        · rcases Nat.lt_or_ge b 52321520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0076 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0077 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52321560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0078 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0079 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52321620 with h5 | h5
        · rcases Nat.lt_or_ge b 52321600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0080 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0081 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0082 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52321700 with h9 | h9
      · rcases Nat.lt_or_ge b 52321680 with h8 | h8
        · rcases Nat.lt_or_ge b 52321660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0083 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0084 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0085 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52321740 with h11 | h11
        · rcases Nat.lt_or_ge b 52321720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0086 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0087 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0088 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52321880 with h18 | h18
    · rcases Nat.lt_or_ge b 52321820 with h15 | h15
      · rcases Nat.lt_or_ge b 52321800 with h14 | h14
        · rcases Nat.lt_or_ge b 52321780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0089 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0090 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0091 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52321860 with h17 | h17
        · rcases Nat.lt_or_ge b 52321840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0092 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0093 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0094 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52321940 with h21 | h21
      · rcases Nat.lt_or_ge b 52321920 with h20 | h20
        · rcases Nat.lt_or_ge b 52321900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0095 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0096 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0097 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52321980 with h23 | h23
        · rcases Nat.lt_or_ge b 52321960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0098 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0099 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0100 b hb (by omega) (by omega)
