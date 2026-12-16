-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-16T03:38:01.194061+00:00
-- url     : https://prove2.me/submissions/f7dea710-bf9d-4468-a0c2-d266dfb3f2b3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_d1.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s01
import Theorems.hex_40.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s02
import Theorems.hex_2d.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s03
import Theorems.hex_ed.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s04
import Theorems.hex_79.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s05
import Theorems.hex_f1.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s06
import Theorems.hex_f2.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s07
import Theorems.hex_5d.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s08
import Theorems.hex_0f.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s09
import Theorems.hex_68.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s10
import Theorems.hex_0f.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s11
import Theorems.hex_4e.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s12
import Theorems.hex_59.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s13
import Theorems.hex_e0.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s14
import Theorems.hex_42.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s15
import Theorems.hex_5b.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s16
import Theorems.hex_13.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s17
import Theorems.hex_7b.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s18
import Theorems.hex_d9.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s19
import Theorems.hex_95.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s20
import Theorems.hex_3e.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s21
import Theorems.hex_20.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s22
import Theorems.hex_36.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s23
import Theorems.hex_59.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s24
import Theorems.hex_65.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s25
import Theorems.hex_69.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s26
import Theorems.hex_4d.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s27
import Theorems.hex_74.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s28
import Theorems.hex_41.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s29
import Theorems.hex_20.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s30
import Theorems.hex_e4.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s31
import Theorems.hex_3c.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s32
import Theorems.hex_96.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s33
import Theorems.hex_36.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s34
import Theorems.hex_1c.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s35
import Theorems.hex_09.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s36
import Theorems.hex_d3.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s37
import Theorems.hex_c6.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s38
import Theorems.hex_4f.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s39
import Theorems.hex_e4.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s40
import Theorems.hex_7f.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s41
import Theorems.hex_31.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s42
import Theorems.hex_97.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s43
import Theorems.hex_61.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s44
import Theorems.hex_19.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s45
import Theorems.hex_7c.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s46
import Theorems.hex_07.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s47
import Theorems.hex_7d.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s48
import Theorems.hex_fd.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s49
import Theorems.hex_f3.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s50
import Theorems.hex_17.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s51
import Theorems.hex_75.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s52
import Theorems.hex_dc.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s53
import Theorems.hex_b9.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s54
import Theorems.hex_76.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s55
import Theorems.hex_ea.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s56
import Theorems.hex_1e.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s57
import Theorems.hex_57.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s58
import Theorems.hex_35.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s59
import Theorems.hex_d0.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s60
import Theorems.hex_d9.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s61
import Theorems.hex_bc.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s62
import Theorems.hex_68.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s63
import Theorems.hex_b5.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s64
import Theorems.hex_97.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s65
import Theorems.hex_66.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s66
import Theorems.hex_17.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s67
import Theorems.hex_34.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s68
import Theorems.hex_b4.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s69
import Theorems.hex_a1.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s70
import Theorems.hex_95.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s71
import Theorems.hex_ac.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s72
import Theorems.hex_4c.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s73
import Theorems.hex_bc.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s74
import Theorems.hex_58.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s75
import Theorems.hex_8c.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s76
import Theorems.hex_90.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s77
import Theorems.hex_4f.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s78
import Theorems.hex_12.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s79
import Theorems.hex_5e.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s80

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19` (blocks [52720000, 52760000)) to 80 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52720000 <= b) (hhi : b < 52760000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52740000 with h39 | h39
  · rcases Nat.lt_or_ge b 52730000 with h19 | h19
    · rcases Nat.lt_or_ge b 52725000 with h9 | h9
      · rcases Nat.lt_or_ge b 52722500 with h4 | h4
        · rcases Nat.lt_or_ge b 52721500 with h2 | h2
          · rcases Nat.lt_or_ge b 52721000 with h1 | h1
            · rcases Nat.lt_or_ge b 52720500 with h0 | h0
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s01 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s02 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s03 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52722000 with h3 | h3
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s04 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s05 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52724000 with h7 | h7
          · rcases Nat.lt_or_ge b 52723500 with h6 | h6
            · rcases Nat.lt_or_ge b 52723000 with h5 | h5
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s06 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s07 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s08 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52724500 with h8 | h8
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s09 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s10 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52727500 with h14 | h14
        · rcases Nat.lt_or_ge b 52726500 with h12 | h12
          · rcases Nat.lt_or_ge b 52726000 with h11 | h11
            · rcases Nat.lt_or_ge b 52725500 with h10 | h10
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s11 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s12 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s13 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52727000 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s14 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s15 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52729000 with h17 | h17
          · rcases Nat.lt_or_ge b 52728500 with h16 | h16
            · rcases Nat.lt_or_ge b 52728000 with h15 | h15
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s16 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s17 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s18 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52729500 with h18 | h18
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s19 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s20 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52735000 with h29 | h29
      · rcases Nat.lt_or_ge b 52732500 with h24 | h24
        · rcases Nat.lt_or_ge b 52731500 with h22 | h22
          · rcases Nat.lt_or_ge b 52731000 with h21 | h21
            · rcases Nat.lt_or_ge b 52730500 with h20 | h20
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s21 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s22 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s23 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52732000 with h23 | h23
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s24 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s25 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52734000 with h27 | h27
          · rcases Nat.lt_or_ge b 52733500 with h26 | h26
            · rcases Nat.lt_or_ge b 52733000 with h25 | h25
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s26 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s27 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s28 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52734500 with h28 | h28
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s29 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s30 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52737500 with h34 | h34
        · rcases Nat.lt_or_ge b 52736500 with h32 | h32
          · rcases Nat.lt_or_ge b 52736000 with h31 | h31
            · rcases Nat.lt_or_ge b 52735500 with h30 | h30
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s31 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s32 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s33 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52737000 with h33 | h33
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s34 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s35 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52739000 with h37 | h37
          · rcases Nat.lt_or_ge b 52738500 with h36 | h36
            · rcases Nat.lt_or_ge b 52738000 with h35 | h35
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s36 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s37 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s38 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52739500 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s39 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s40 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52750000 with h59 | h59
    · rcases Nat.lt_or_ge b 52745000 with h49 | h49
      · rcases Nat.lt_or_ge b 52742500 with h44 | h44
        · rcases Nat.lt_or_ge b 52741500 with h42 | h42
          · rcases Nat.lt_or_ge b 52741000 with h41 | h41
            · rcases Nat.lt_or_ge b 52740500 with h40 | h40
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s41 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s42 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s43 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52742000 with h43 | h43
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s44 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s45 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52744000 with h47 | h47
          · rcases Nat.lt_or_ge b 52743500 with h46 | h46
            · rcases Nat.lt_or_ge b 52743000 with h45 | h45
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s46 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s47 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s48 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52744500 with h48 | h48
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s49 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s50 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52747500 with h54 | h54
        · rcases Nat.lt_or_ge b 52746500 with h52 | h52
          · rcases Nat.lt_or_ge b 52746000 with h51 | h51
            · rcases Nat.lt_or_ge b 52745500 with h50 | h50
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s51 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s52 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s53 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52747000 with h53 | h53
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s54 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s55 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52749000 with h57 | h57
          · rcases Nat.lt_or_ge b 52748500 with h56 | h56
            · rcases Nat.lt_or_ge b 52748000 with h55 | h55
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s56 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s57 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s58 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52749500 with h58 | h58
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s59 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s60 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52755000 with h69 | h69
      · rcases Nat.lt_or_ge b 52752500 with h64 | h64
        · rcases Nat.lt_or_ge b 52751500 with h62 | h62
          · rcases Nat.lt_or_ge b 52751000 with h61 | h61
            · rcases Nat.lt_or_ge b 52750500 with h60 | h60
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s61 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s62 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s63 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52752000 with h63 | h63
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s64 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s65 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52754000 with h67 | h67
          · rcases Nat.lt_or_ge b 52753500 with h66 | h66
            · rcases Nat.lt_or_ge b 52753000 with h65 | h65
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s66 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s67 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s68 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52754500 with h68 | h68
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s69 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s70 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52757500 with h74 | h74
        · rcases Nat.lt_or_ge b 52756500 with h72 | h72
          · rcases Nat.lt_or_ge b 52756000 with h71 | h71
            · rcases Nat.lt_or_ge b 52755500 with h70 | h70
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s71 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s72 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s73 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52757000 with h73 | h73
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s74 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s75 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52759000 with h77 | h77
          · rcases Nat.lt_or_ge b 52758500 with h76 | h76
            · rcases Nat.lt_or_ge b 52758000 with h75 | h75
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s76 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s77 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s78 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 52759500 with h78 | h78
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s79 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s80 b hb (by omega) (by omega)
