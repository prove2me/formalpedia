-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_s38
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-19T11:38:36.323181+00:00
-- url     : https://prove2.me/submissions/f9eaa7e4-5592-4697-ae36-2abf33abd4ed

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_9a.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0926
import Theorems.hex_e5.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0927
import Theorems.hex_27.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0928
import Theorems.hex_e2.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0929
import Theorems.hex_14.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0930
import Theorems.hex_95.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0931
import Theorems.hex_35.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0932
import Theorems.hex_af.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0933
import Theorems.hex_5a.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0934
import Theorems.hex_41.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0935
import Theorems.hex_ad.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0936
import Theorems.hex_99.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0937
import Theorems.hex_c7.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0938
import Theorems.hex_b0.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0939
import Theorems.hex_b6.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0940
import Theorems.hex_bd.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0941
import Theorems.hex_1f.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0942
import Theorems.hex_0c.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0943
import Theorems.hex_25.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0944
import Theorems.hex_b4.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0945
import Theorems.hex_17.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0946
import Theorems.hex_66.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0947
import Theorems.hex_96.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0948
import Theorems.hex_1f.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0949
import Theorems.hex_ac.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0950

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_s38` (blocks [53298500, 53299000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 53298500 <= b) (hhi : b < 53299000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 53298760 with h12 | h12
  · rcases Nat.lt_or_ge b 53298640 with h6 | h6
    · rcases Nat.lt_or_ge b 53298580 with h3 | h3
      · rcases Nat.lt_or_ge b 53298540 with h1 | h1
        · rcases Nat.lt_or_ge b 53298520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0926 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0927 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 53298560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0928 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0929 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53298620 with h5 | h5
        · rcases Nat.lt_or_ge b 53298600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0930 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0931 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0932 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53298700 with h9 | h9
      · rcases Nat.lt_or_ge b 53298680 with h8 | h8
        · rcases Nat.lt_or_ge b 53298660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0933 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0934 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0935 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53298740 with h11 | h11
        · rcases Nat.lt_or_ge b 53298720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0936 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0937 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0938 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 53298880 with h18 | h18
    · rcases Nat.lt_or_ge b 53298820 with h15 | h15
      · rcases Nat.lt_or_ge b 53298800 with h14 | h14
        · rcases Nat.lt_or_ge b 53298780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0939 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0940 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0941 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53298860 with h17 | h17
        · rcases Nat.lt_or_ge b 53298840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0942 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0943 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0944 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53298940 with h21 | h21
      · rcases Nat.lt_or_ge b 53298920 with h20 | h20
        · rcases Nat.lt_or_ge b 53298900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0945 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0946 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0947 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53298980 with h23 | h23
        · rcases Nat.lt_or_ge b 53298960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0948 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0949 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0950 b hb (by omega) (by omega)
