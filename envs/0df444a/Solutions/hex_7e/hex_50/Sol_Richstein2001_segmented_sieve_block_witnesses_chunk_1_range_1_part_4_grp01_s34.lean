-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_s34
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T22:38:38.899469+00:00
-- url     : https://prove2.me/submissions/4ca7f2d0-00de-4e57-bac0-bd82bb4c212b

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_b5.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0826
import Theorems.hex_d6.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0827
import Theorems.hex_80.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0828
import Theorems.hex_dd.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0829
import Theorems.hex_c2.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0830
import Theorems.hex_18.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0831
import Theorems.hex_8f.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0832
import Theorems.hex_8f.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0833
import Theorems.hex_fb.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0834
import Theorems.hex_ec.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0835
import Theorems.hex_1a.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0836
import Theorems.hex_37.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0837
import Theorems.hex_b8.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0838
import Theorems.hex_70.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0839
import Theorems.hex_7e.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0840
import Theorems.hex_7e.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0841
import Theorems.hex_91.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0842
import Theorems.hex_0a.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0843
import Theorems.hex_79.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0844
import Theorems.hex_50.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0845
import Theorems.hex_19.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0846
import Theorems.hex_ad.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0847
import Theorems.hex_9d.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0848
import Theorems.hex_7f.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0849
import Theorems.hex_30.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0850

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_s34` (blocks [53016500, 53017000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 53016500 <= b) (hhi : b < 53017000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 53016760 with h12 | h12
  · rcases Nat.lt_or_ge b 53016640 with h6 | h6
    · rcases Nat.lt_or_ge b 53016580 with h3 | h3
      · rcases Nat.lt_or_ge b 53016540 with h1 | h1
        · rcases Nat.lt_or_ge b 53016520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0826 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0827 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 53016560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0828 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0829 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53016620 with h5 | h5
        · rcases Nat.lt_or_ge b 53016600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0830 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0831 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0832 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53016700 with h9 | h9
      · rcases Nat.lt_or_ge b 53016680 with h8 | h8
        · rcases Nat.lt_or_ge b 53016660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0833 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0834 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0835 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53016740 with h11 | h11
        · rcases Nat.lt_or_ge b 53016720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0836 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0837 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0838 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 53016880 with h18 | h18
    · rcases Nat.lt_or_ge b 53016820 with h15 | h15
      · rcases Nat.lt_or_ge b 53016800 with h14 | h14
        · rcases Nat.lt_or_ge b 53016780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0839 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0840 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0841 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53016860 with h17 | h17
        · rcases Nat.lt_or_ge b 53016840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0842 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0843 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0844 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53016940 with h21 | h21
      · rcases Nat.lt_or_ge b 53016920 with h20 | h20
        · rcases Nat.lt_or_ge b 53016900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0845 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0846 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0847 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53016980 with h23 | h23
        · rcases Nat.lt_or_ge b 53016960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0848 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0849 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k0850 b hb (by omega) (by omega)
