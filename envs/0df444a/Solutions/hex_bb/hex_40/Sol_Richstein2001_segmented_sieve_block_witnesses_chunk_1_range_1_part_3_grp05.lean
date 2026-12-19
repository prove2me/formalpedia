-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-19T04:02:04.730743+00:00
-- url     : https://prove2.me/submissions/f4b6922f-99a8-4f54-a422-d012985394d2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_c7.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s01b
import Theorems.hex_2f.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s02b
import Theorems.hex_bc.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s03b
import Theorems.hex_66.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s04b
import Theorems.hex_0c.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s05b
import Theorems.hex_c6.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s06b
import Theorems.hex_e5.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s07b
import Theorems.hex_de.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s08b
import Theorems.hex_91.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s09b
import Theorems.hex_c7.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s10b
import Theorems.hex_5a.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s11b
import Theorems.hex_20.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s12b
import Theorems.hex_bd.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s13b
import Theorems.hex_a8.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s14b
import Theorems.hex_d4.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s15b
import Theorems.hex_47.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s16b
import Theorems.hex_de.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s17b
import Theorems.hex_81.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s18b
import Theorems.hex_45.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s19b
import Theorems.hex_c5.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s20b
import Theorems.hex_be.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s21b
import Theorems.hex_86.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s22b
import Theorems.hex_87.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s23b
import Theorems.hex_14.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s24b
import Theorems.hex_c2.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s25b
import Theorems.hex_aa.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s26b
import Theorems.hex_61.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s27b
import Theorems.hex_57.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s28b
import Theorems.hex_f3.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s29b
import Theorems.hex_56.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s30b
import Theorems.hex_ab.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s31b
import Theorems.hex_07.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s32b
import Theorems.hex_1f.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s33b
import Theorems.hex_cd.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s34b
import Theorems.hex_83.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s35b
import Theorems.hex_37.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s36b
import Theorems.hex_34.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s37b
import Theorems.hex_2a.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s38b
import Theorems.hex_ef.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s39b
import Theorems.hex_bc.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s40b
import Theorems.hex_67.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s41b
import Theorems.hex_97.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s42b
import Theorems.hex_73.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s43b
import Theorems.hex_b7.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s44b
import Theorems.hex_fd.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s45b
import Theorems.hex_67.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s46b
import Theorems.hex_e9.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s47b
import Theorems.hex_28.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s48b
import Theorems.hex_88.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s49b
import Theorems.hex_ab.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s50b
import Theorems.hex_f6.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s51b
import Theorems.hex_a8.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s52b
import Theorems.hex_b9.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s53b
import Theorems.hex_64.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s54b
import Theorems.hex_6a.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s55b
import Theorems.hex_18.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s56b
import Theorems.hex_db.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s57b
import Theorems.hex_a5.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s58b
import Theorems.hex_08.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s59b
import Theorems.hex_e3.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s60b
import Theorems.hex_e1.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s61b
import Theorems.hex_ad.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s62b
import Theorems.hex_cd.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s63b
import Theorems.hex_c5.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s64b
import Theorems.hex_26.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s65b
import Theorems.hex_72.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s66b
import Theorems.hex_1e.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s67b
import Theorems.hex_82.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s68b
import Theorems.hex_cd.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s69b
import Theorems.hex_59.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s70b
import Theorems.hex_c4.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s71b
import Theorems.hex_c7.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s72b
import Theorems.hex_fe.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s73b
import Theorems.hex_6a.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s74b
import Theorems.hex_0f.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s75b
import Theorems.hex_db.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s76b
import Theorems.hex_66.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s77b
import Theorems.hex_33.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s78b
import Theorems.hex_98.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s79b
import Theorems.hex_4e.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s80b

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05` (blocks [52160000, 52200000)) to 80 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52160000 <= b) (hhi : b < 52200000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52180000 with h39 | h39
  · rcases Nat.lt_or_ge b 52170000 with h19 | h19
    · rcases Nat.lt_or_ge b 52165000 with h9 | h9
      · rcases Nat.lt_or_ge b 52162500 with h4 | h4
        · rcases Nat.lt_or_ge b 52161500 with h2 | h2
          · rcases Nat.lt_or_ge b 52161000 with h1 | h1
            · rcases Nat.lt_or_ge b 52160500 with h0 | h0
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s01b b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s02b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s03b b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52162000 with h3 | h3
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s04b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s05b b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52164000 with h7 | h7
          · rcases Nat.lt_or_ge b 52163500 with h6 | h6
            · rcases Nat.lt_or_ge b 52163000 with h5 | h5
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s06b b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s07b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s08b b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52164500 with h8 | h8
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s09b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s10b b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52167500 with h14 | h14
        · rcases Nat.lt_or_ge b 52166500 with h12 | h12
          · rcases Nat.lt_or_ge b 52166000 with h11 | h11
            · rcases Nat.lt_or_ge b 52165500 with h10 | h10
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s11b b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s12b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s13b b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52167000 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s14b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s15b b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52169000 with h17 | h17
          · rcases Nat.lt_or_ge b 52168500 with h16 | h16
            · rcases Nat.lt_or_ge b 52168000 with h15 | h15
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s16b b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s17b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s18b b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52169500 with h18 | h18
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s19b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s20b b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52175000 with h29 | h29
      · rcases Nat.lt_or_ge b 52172500 with h24 | h24
        · rcases Nat.lt_or_ge b 52171500 with h22 | h22
          · rcases Nat.lt_or_ge b 52171000 with h21 | h21
            · rcases Nat.lt_or_ge b 52170500 with h20 | h20
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s21b b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s22b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s23b b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52172000 with h23 | h23
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s24b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s25b b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52174000 with h27 | h27
          · rcases Nat.lt_or_ge b 52173500 with h26 | h26
            · rcases Nat.lt_or_ge b 52173000 with h25 | h25
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s26b b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s27b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s28b b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52174500 with h28 | h28
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s29b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s30b b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52177500 with h34 | h34
        · rcases Nat.lt_or_ge b 52176500 with h32 | h32
          · rcases Nat.lt_or_ge b 52176000 with h31 | h31
            · rcases Nat.lt_or_ge b 52175500 with h30 | h30
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s31b b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s32b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s33b b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52177000 with h33 | h33
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s34b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s35b b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52179000 with h37 | h37
          · rcases Nat.lt_or_ge b 52178500 with h36 | h36
            · rcases Nat.lt_or_ge b 52178000 with h35 | h35
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s36b b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s37b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s38b b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52179500 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s39b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s40b b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52190000 with h59 | h59
    · rcases Nat.lt_or_ge b 52185000 with h49 | h49
      · rcases Nat.lt_or_ge b 52182500 with h44 | h44
        · rcases Nat.lt_or_ge b 52181500 with h42 | h42
          · rcases Nat.lt_or_ge b 52181000 with h41 | h41
            · rcases Nat.lt_or_ge b 52180500 with h40 | h40
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s41b b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s42b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s43b b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52182000 with h43 | h43
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s44b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s45b b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52184000 with h47 | h47
          · rcases Nat.lt_or_ge b 52183500 with h46 | h46
            · rcases Nat.lt_or_ge b 52183000 with h45 | h45
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s46b b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s47b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s48b b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52184500 with h48 | h48
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s49b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s50b b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52187500 with h54 | h54
        · rcases Nat.lt_or_ge b 52186500 with h52 | h52
          · rcases Nat.lt_or_ge b 52186000 with h51 | h51
            · rcases Nat.lt_or_ge b 52185500 with h50 | h50
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s51b b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s52b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s53b b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52187000 with h53 | h53
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s54b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s55b b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52189000 with h57 | h57
          · rcases Nat.lt_or_ge b 52188500 with h56 | h56
            · rcases Nat.lt_or_ge b 52188000 with h55 | h55
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s56b b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s57b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s58b b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52189500 with h58 | h58
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s59b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s60b b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52195000 with h69 | h69
      · rcases Nat.lt_or_ge b 52192500 with h64 | h64
        · rcases Nat.lt_or_ge b 52191500 with h62 | h62
          · rcases Nat.lt_or_ge b 52191000 with h61 | h61
            · rcases Nat.lt_or_ge b 52190500 with h60 | h60
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s61b b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s62b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s63b b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52192000 with h63 | h63
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s64b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s65b b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52194000 with h67 | h67
          · rcases Nat.lt_or_ge b 52193500 with h66 | h66
            · rcases Nat.lt_or_ge b 52193000 with h65 | h65
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s66b b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s67b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s68b b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52194500 with h68 | h68
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s69b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s70b b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52197500 with h74 | h74
        · rcases Nat.lt_or_ge b 52196500 with h72 | h72
          · rcases Nat.lt_or_ge b 52196000 with h71 | h71
            · rcases Nat.lt_or_ge b 52195500 with h70 | h70
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s71b b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s72b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s73b b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52197000 with h73 | h73
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s74b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s75b b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52199000 with h77 | h77
          · rcases Nat.lt_or_ge b 52198500 with h76 | h76
            · rcases Nat.lt_or_ge b 52198000 with h75 | h75
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s76b b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s77b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s78b b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52199500 with h78 | h78
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s79b b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp05_s80b b hb (by omega) (by omega)
