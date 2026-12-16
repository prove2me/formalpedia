-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_s02
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-16T12:00:06.463487+00:00
-- url     : https://prove2.me/submissions/5669b414-ba1c-434f-8c6d-fc080fc67017

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_4c.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0026
import Theorems.hex_f5.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0027
import Theorems.hex_5a.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0028
import Theorems.hex_c5.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0029
import Theorems.hex_a8.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0030
import Theorems.hex_ef.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0031
import Theorems.hex_d5.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0032
import Theorems.hex_1e.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0033
import Theorems.hex_66.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0034
import Theorems.hex_14.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0035
import Theorems.hex_99.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0036
import Theorems.hex_fd.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0037
import Theorems.hex_c0.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0038
import Theorems.hex_48.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0039
import Theorems.hex_56.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0040
import Theorems.hex_e2.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0041
import Theorems.hex_27.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0042
import Theorems.hex_95.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0043
import Theorems.hex_8a.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0044
import Theorems.hex_9a.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0045
import Theorems.hex_c5.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0046
import Theorems.hex_ce.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0047
import Theorems.hex_7f.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0048
import Theorems.hex_3f.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0049
import Theorems.hex_46.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0050

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_s02` (blocks [52800500, 52801000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52800500 <= b) (hhi : b < 52801000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52800760 with h12 | h12
  · rcases Nat.lt_or_ge b 52800640 with h6 | h6
    · rcases Nat.lt_or_ge b 52800580 with h3 | h3
      · rcases Nat.lt_or_ge b 52800540 with h1 | h1
        · rcases Nat.lt_or_ge b 52800520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0026 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0027 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52800560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0028 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0029 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52800620 with h5 | h5
        · rcases Nat.lt_or_ge b 52800600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0030 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0031 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0032 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52800700 with h9 | h9
      · rcases Nat.lt_or_ge b 52800680 with h8 | h8
        · rcases Nat.lt_or_ge b 52800660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0033 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0034 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0035 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52800740 with h11 | h11
        · rcases Nat.lt_or_ge b 52800720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0036 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0037 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0038 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52800880 with h18 | h18
    · rcases Nat.lt_or_ge b 52800820 with h15 | h15
      · rcases Nat.lt_or_ge b 52800800 with h14 | h14
        · rcases Nat.lt_or_ge b 52800780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0039 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0040 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0041 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52800860 with h17 | h17
        · rcases Nat.lt_or_ge b 52800840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0042 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0043 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0044 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52800940 with h21 | h21
      · rcases Nat.lt_or_ge b 52800920 with h20 | h20
        · rcases Nat.lt_or_ge b 52800900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0045 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0046 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0047 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52800980 with h23 | h23
        · rcases Nat.lt_or_ge b 52800960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0048 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0049 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0050 b hb (by omega) (by omega)
