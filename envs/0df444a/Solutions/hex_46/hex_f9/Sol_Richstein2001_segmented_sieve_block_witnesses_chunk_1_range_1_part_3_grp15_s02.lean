-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_s02
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-17T17:33:39.16613+00:00
-- url     : https://prove2.me/submissions/e585c585-45cd-46cd-9e3d-3d11bbeac517

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_ed.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0026
import Theorems.hex_9b.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0027
import Theorems.hex_48.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0028
import Theorems.hex_54.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0029
import Theorems.hex_57.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0030
import Theorems.hex_b4.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0031
import Theorems.hex_9f.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0032
import Theorems.hex_9b.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0033
import Theorems.hex_f1.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0034
import Theorems.hex_21.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0035
import Theorems.hex_c6.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0036
import Theorems.hex_7c.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0037
import Theorems.hex_2b.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0038
import Theorems.hex_6d.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0039
import Theorems.hex_b0.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0040
import Theorems.hex_e6.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0041
import Theorems.hex_cd.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0042
import Theorems.hex_cf.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0043
import Theorems.hex_47.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0044
import Theorems.hex_e8.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0045
import Theorems.hex_66.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0046
import Theorems.hex_f7.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0047
import Theorems.hex_8e.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0048
import Theorems.hex_16.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0049
import Theorems.hex_33.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0050

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_s02` (blocks [52560500, 52561000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52560500 <= b) (hhi : b < 52561000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52560760 with h12 | h12
  · rcases Nat.lt_or_ge b 52560640 with h6 | h6
    · rcases Nat.lt_or_ge b 52560580 with h3 | h3
      · rcases Nat.lt_or_ge b 52560540 with h1 | h1
        · rcases Nat.lt_or_ge b 52560520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0026 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0027 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52560560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0028 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0029 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52560620 with h5 | h5
        · rcases Nat.lt_or_ge b 52560600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0030 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0031 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0032 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52560700 with h9 | h9
      · rcases Nat.lt_or_ge b 52560680 with h8 | h8
        · rcases Nat.lt_or_ge b 52560660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0033 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0034 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0035 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52560740 with h11 | h11
        · rcases Nat.lt_or_ge b 52560720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0036 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0037 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0038 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52560880 with h18 | h18
    · rcases Nat.lt_or_ge b 52560820 with h15 | h15
      · rcases Nat.lt_or_ge b 52560800 with h14 | h14
        · rcases Nat.lt_or_ge b 52560780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0039 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0040 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0041 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52560860 with h17 | h17
        · rcases Nat.lt_or_ge b 52560840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0042 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0043 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0044 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52560940 with h21 | h21
      · rcases Nat.lt_or_ge b 52560920 with h20 | h20
        · rcases Nat.lt_or_ge b 52560900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0045 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0046 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0047 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52560980 with h23 | h23
        · rcases Nat.lt_or_ge b 52560960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0048 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0049 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k0050 b hb (by omega) (by omega)
