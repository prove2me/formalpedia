-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_s80
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-19T13:32:47.506078+00:00
-- url     : https://prove2.me/submissions/f3bf49d9-f442-4147-8836-371b5c29e0c3

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_3d.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1976
import Theorems.hex_c8.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1977
import Theorems.hex_b1.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1978
import Theorems.hex_37.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1979
import Theorems.hex_e3.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1980
import Theorems.hex_f0.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1981
import Theorems.hex_fd.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1982
import Theorems.hex_ba.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1983
import Theorems.hex_d0.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1984
import Theorems.hex_6c.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1985
import Theorems.hex_8f.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1986
import Theorems.hex_64.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1987
import Theorems.hex_99.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1988
import Theorems.hex_d9.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1989
import Theorems.hex_22.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1990
import Theorems.hex_cd.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1991
import Theorems.hex_87.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1992
import Theorems.hex_92.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1993
import Theorems.hex_ec.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1994
import Theorems.hex_35.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1995
import Theorems.hex_c6.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1996
import Theorems.hex_02.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1997
import Theorems.hex_01.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1998
import Theorems.hex_0b.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1999
import Theorems.hex_f2.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k2000

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_s80` (blocks [53319500, 53320000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 53319500 <= b) (hhi : b < 53320000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 53319760 with h12 | h12
  · rcases Nat.lt_or_ge b 53319640 with h6 | h6
    · rcases Nat.lt_or_ge b 53319580 with h3 | h3
      · rcases Nat.lt_or_ge b 53319540 with h1 | h1
        · rcases Nat.lt_or_ge b 53319520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1976 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1977 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 53319560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1978 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1979 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53319620 with h5 | h5
        · rcases Nat.lt_or_ge b 53319600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1980 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1981 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1982 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53319700 with h9 | h9
      · rcases Nat.lt_or_ge b 53319680 with h8 | h8
        · rcases Nat.lt_or_ge b 53319660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1983 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1984 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1985 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53319740 with h11 | h11
        · rcases Nat.lt_or_ge b 53319720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1986 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1987 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1988 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 53319880 with h18 | h18
    · rcases Nat.lt_or_ge b 53319820 with h15 | h15
      · rcases Nat.lt_or_ge b 53319800 with h14 | h14
        · rcases Nat.lt_or_ge b 53319780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1989 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1990 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1991 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53319860 with h17 | h17
        · rcases Nat.lt_or_ge b 53319840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1992 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1993 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1994 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53319940 with h21 | h21
      · rcases Nat.lt_or_ge b 53319920 with h20 | h20
        · rcases Nat.lt_or_ge b 53319900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1995 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1996 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1997 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53319980 with h23 | h23
        · rcases Nat.lt_or_ge b 53319960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1998 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1999 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k2000 b hb (by omega) (by omega)
