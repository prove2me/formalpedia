-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_s34
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T04:24:54.446398+00:00
-- url     : https://prove2.me/submissions/b60c6270-0cf8-4995-be41-a915024d1f47

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_d9.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0826
import Theorems.hex_c0.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0827
import Theorems.hex_a8.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0828
import Theorems.hex_b8.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0829
import Theorems.hex_64.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0830
import Theorems.hex_32.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0831
import Theorems.hex_5f.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0832
import Theorems.hex_49.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0833
import Theorems.hex_5d.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0834
import Theorems.hex_de.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0835
import Theorems.hex_a9.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0836
import Theorems.hex_be.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0837
import Theorems.hex_b7.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0838
import Theorems.hex_fc.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0839
import Theorems.hex_cb.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0840
import Theorems.hex_c2.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0841
import Theorems.hex_cf.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0842
import Theorems.hex_8c.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0843
import Theorems.hex_f1.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0844
import Theorems.hex_44.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0845
import Theorems.hex_64.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0846
import Theorems.hex_88.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0847
import Theorems.hex_6f.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0848
import Theorems.hex_32.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0849
import Theorems.hex_70.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0850

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_s34` (blocks [52336500, 52337000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52336500 <= b) (hhi : b < 52337000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52336760 with h12 | h12
  · rcases Nat.lt_or_ge b 52336640 with h6 | h6
    · rcases Nat.lt_or_ge b 52336580 with h3 | h3
      · rcases Nat.lt_or_ge b 52336540 with h1 | h1
        · rcases Nat.lt_or_ge b 52336520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0826 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0827 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52336560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0828 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0829 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52336620 with h5 | h5
        · rcases Nat.lt_or_ge b 52336600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0830 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0831 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0832 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52336700 with h9 | h9
      · rcases Nat.lt_or_ge b 52336680 with h8 | h8
        · rcases Nat.lt_or_ge b 52336660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0833 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0834 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0835 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52336740 with h11 | h11
        · rcases Nat.lt_or_ge b 52336720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0836 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0837 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0838 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52336880 with h18 | h18
    · rcases Nat.lt_or_ge b 52336820 with h15 | h15
      · rcases Nat.lt_or_ge b 52336800 with h14 | h14
        · rcases Nat.lt_or_ge b 52336780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0839 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0840 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0841 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52336860 with h17 | h17
        · rcases Nat.lt_or_ge b 52336840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0842 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0843 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0844 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52336940 with h21 | h21
      · rcases Nat.lt_or_ge b 52336920 with h20 | h20
        · rcases Nat.lt_or_ge b 52336900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0845 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0846 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0847 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52336980 with h23 | h23
        · rcases Nat.lt_or_ge b 52336960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0848 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0849 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0850 b hb (by omega) (by omega)
