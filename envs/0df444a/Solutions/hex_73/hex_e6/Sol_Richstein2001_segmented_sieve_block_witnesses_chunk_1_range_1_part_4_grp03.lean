-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-19T04:53:41.403002+00:00
-- url     : https://prove2.me/submissions/4571f0e8-e2d6-41d0-a42d-67ae52bf7988

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_e8.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s01
import Theorems.hex_54.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s02
import Theorems.hex_11.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s03
import Theorems.hex_68.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s04
import Theorems.hex_aa.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s05
import Theorems.hex_bc.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s06
import Theorems.hex_68.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s07
import Theorems.hex_5e.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s08
import Theorems.hex_10.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s09
import Theorems.hex_87.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s10
import Theorems.hex_4d.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s11
import Theorems.hex_6e.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s12
import Theorems.hex_62.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s13
import Theorems.hex_04.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s14
import Theorems.hex_9b.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s15
import Theorems.hex_e1.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s16
import Theorems.hex_50.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s17
import Theorems.hex_2e.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s18
import Theorems.hex_40.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s19
import Theorems.hex_23.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s20
import Theorems.hex_ce.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s21
import Theorems.hex_9a.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s22
import Theorems.hex_3f.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s23
import Theorems.hex_05.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s24
import Theorems.hex_bb.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s25
import Theorems.hex_61.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s26
import Theorems.hex_4c.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s27
import Theorems.hex_23.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s28
import Theorems.hex_9e.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s29
import Theorems.hex_5e.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s30
import Theorems.hex_20.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s31
import Theorems.hex_e4.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s32
import Theorems.hex_68.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s33
import Theorems.hex_76.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s34
import Theorems.hex_a6.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s35
import Theorems.hex_55.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s36
import Theorems.hex_24.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s37
import Theorems.hex_00.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s38
import Theorems.hex_00.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s39
import Theorems.hex_a9.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s40
import Theorems.hex_22.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s41
import Theorems.hex_eb.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s42
import Theorems.hex_84.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s43
import Theorems.hex_42.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s44
import Theorems.hex_f1.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s45
import Theorems.hex_77.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s46
import Theorems.hex_8c.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s47
import Theorems.hex_35.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s48
import Theorems.hex_f8.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s49
import Theorems.hex_df.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s50
import Theorems.hex_f7.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s51
import Theorems.hex_f2.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s52
import Theorems.hex_4e.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s53
import Theorems.hex_c6.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s54
import Theorems.hex_75.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s55
import Theorems.hex_a1.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s56
import Theorems.hex_ed.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s57
import Theorems.hex_a3.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s58
import Theorems.hex_91.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s59
import Theorems.hex_02.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s60
import Theorems.hex_5d.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s61
import Theorems.hex_a9.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s62
import Theorems.hex_bc.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s63
import Theorems.hex_9f.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s64
import Theorems.hex_4a.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s65
import Theorems.hex_26.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s66
import Theorems.hex_4d.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s67
import Theorems.hex_7c.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s68
import Theorems.hex_3f.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s69
import Theorems.hex_77.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s70
import Theorems.hex_33.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s71
import Theorems.hex_7e.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s72
import Theorems.hex_96.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s73
import Theorems.hex_1d.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s74
import Theorems.hex_4e.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s75
import Theorems.hex_07.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s76
import Theorems.hex_b2.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s77
import Theorems.hex_19.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s78
import Theorems.hex_c9.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s79
import Theorems.hex_ad.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s80

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03` (blocks [53080000, 53120000)) to 80 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 53080000 <= b) (hhi : b < 53120000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 53100000 with h39 | h39
  · rcases Nat.lt_or_ge b 53090000 with h19 | h19
    · rcases Nat.lt_or_ge b 53085000 with h9 | h9
      · rcases Nat.lt_or_ge b 53082500 with h4 | h4
        · rcases Nat.lt_or_ge b 53081500 with h2 | h2
          · rcases Nat.lt_or_ge b 53081000 with h1 | h1
            · rcases Nat.lt_or_ge b 53080500 with h0 | h0
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s01 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s02 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s03 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 53082000 with h3 | h3
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s04 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s05 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 53084000 with h7 | h7
          · rcases Nat.lt_or_ge b 53083500 with h6 | h6
            · rcases Nat.lt_or_ge b 53083000 with h5 | h5
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s06 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s07 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s08 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 53084500 with h8 | h8
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s09 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s10 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53087500 with h14 | h14
        · rcases Nat.lt_or_ge b 53086500 with h12 | h12
          · rcases Nat.lt_or_ge b 53086000 with h11 | h11
            · rcases Nat.lt_or_ge b 53085500 with h10 | h10
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s11 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s12 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s13 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 53087000 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s14 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s15 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 53089000 with h17 | h17
          · rcases Nat.lt_or_ge b 53088500 with h16 | h16
            · rcases Nat.lt_or_ge b 53088000 with h15 | h15
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s16 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s17 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s18 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 53089500 with h18 | h18
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s19 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s20 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53095000 with h29 | h29
      · rcases Nat.lt_or_ge b 53092500 with h24 | h24
        · rcases Nat.lt_or_ge b 53091500 with h22 | h22
          · rcases Nat.lt_or_ge b 53091000 with h21 | h21
            · rcases Nat.lt_or_ge b 53090500 with h20 | h20
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s21 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s22 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s23 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 53092000 with h23 | h23
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s24 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s25 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 53094000 with h27 | h27
          · rcases Nat.lt_or_ge b 53093500 with h26 | h26
            · rcases Nat.lt_or_ge b 53093000 with h25 | h25
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s26 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s27 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s28 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 53094500 with h28 | h28
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s29 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s30 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53097500 with h34 | h34
        · rcases Nat.lt_or_ge b 53096500 with h32 | h32
          · rcases Nat.lt_or_ge b 53096000 with h31 | h31
            · rcases Nat.lt_or_ge b 53095500 with h30 | h30
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s31 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s32 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s33 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 53097000 with h33 | h33
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s34 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s35 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 53099000 with h37 | h37
          · rcases Nat.lt_or_ge b 53098500 with h36 | h36
            · rcases Nat.lt_or_ge b 53098000 with h35 | h35
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s36 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s37 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s38 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 53099500 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s39 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s40 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 53110000 with h59 | h59
    · rcases Nat.lt_or_ge b 53105000 with h49 | h49
      · rcases Nat.lt_or_ge b 53102500 with h44 | h44
        · rcases Nat.lt_or_ge b 53101500 with h42 | h42
          · rcases Nat.lt_or_ge b 53101000 with h41 | h41
            · rcases Nat.lt_or_ge b 53100500 with h40 | h40
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s41 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s42 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s43 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 53102000 with h43 | h43
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s44 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s45 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 53104000 with h47 | h47
          · rcases Nat.lt_or_ge b 53103500 with h46 | h46
            · rcases Nat.lt_or_ge b 53103000 with h45 | h45
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s46 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s47 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s48 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 53104500 with h48 | h48
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s49 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s50 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53107500 with h54 | h54
        · rcases Nat.lt_or_ge b 53106500 with h52 | h52
          · rcases Nat.lt_or_ge b 53106000 with h51 | h51
            · rcases Nat.lt_or_ge b 53105500 with h50 | h50
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s51 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s52 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s53 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 53107000 with h53 | h53
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s54 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s55 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 53109000 with h57 | h57
          · rcases Nat.lt_or_ge b 53108500 with h56 | h56
            · rcases Nat.lt_or_ge b 53108000 with h55 | h55
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s56 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s57 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s58 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 53109500 with h58 | h58
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s59 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s60 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53115000 with h69 | h69
      · rcases Nat.lt_or_ge b 53112500 with h64 | h64
        · rcases Nat.lt_or_ge b 53111500 with h62 | h62
          · rcases Nat.lt_or_ge b 53111000 with h61 | h61
            · rcases Nat.lt_or_ge b 53110500 with h60 | h60
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s61 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s62 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s63 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 53112000 with h63 | h63
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s64 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s65 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 53114000 with h67 | h67
          · rcases Nat.lt_or_ge b 53113500 with h66 | h66
            · rcases Nat.lt_or_ge b 53113000 with h65 | h65
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s66 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s67 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s68 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 53114500 with h68 | h68
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s69 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s70 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53117500 with h74 | h74
        · rcases Nat.lt_or_ge b 53116500 with h72 | h72
          · rcases Nat.lt_or_ge b 53116000 with h71 | h71
            · rcases Nat.lt_or_ge b 53115500 with h70 | h70
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s71 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s72 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s73 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 53117000 with h73 | h73
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s74 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s75 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 53119000 with h77 | h77
          · rcases Nat.lt_or_ge b 53118500 with h76 | h76
            · rcases Nat.lt_or_ge b 53118000 with h75 | h75
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s76 b hb (by omega) (by omega)
              · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s77 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s78 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 53119500 with h78 | h78
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s79 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s80 b hb (by omega) (by omega)
