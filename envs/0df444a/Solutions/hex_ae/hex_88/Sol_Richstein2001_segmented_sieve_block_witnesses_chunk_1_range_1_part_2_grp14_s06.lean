-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_s06
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-13T16:46:27.829231+00:00
-- url     : https://prove2.me/submissions/ea2f105f-1c7b-4003-99cf-f42ed7d8ebce

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_ed.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0251
import Theorems.hex_3a.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0252
import Theorems.hex_16.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0253
import Theorems.hex_54.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0254
import Theorems.hex_91.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0255
import Theorems.hex_6f.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0256
import Theorems.hex_87.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0257
import Theorems.hex_21.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0258
import Theorems.hex_c5.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0259
import Theorems.hex_87.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0260
import Theorems.hex_01.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0261
import Theorems.hex_2b.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0262
import Theorems.hex_0c.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0263
import Theorems.hex_e5.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0264
import Theorems.hex_d1.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0265
import Theorems.hex_d1.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0266
import Theorems.hex_e3.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0267
import Theorems.hex_9b.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0268
import Theorems.hex_99.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0269
import Theorems.hex_0c.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0270
import Theorems.hex_e2.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0271
import Theorems.hex_de.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0272
import Theorems.hex_15.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0273
import Theorems.hex_19.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0274
import Theorems.hex_d5.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0275
import Theorems.hex_db.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0276
import Theorems.hex_9e.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0277
import Theorems.hex_b2.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0278
import Theorems.hex_f7.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0279
import Theorems.hex_90.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0280
import Theorems.hex_21.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0281
import Theorems.hex_fb.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0282
import Theorems.hex_a7.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0283
import Theorems.hex_f0.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0284
import Theorems.hex_50.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0285
import Theorems.hex_53.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0286
import Theorems.hex_88.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0287
import Theorems.hex_c4.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0288
import Theorems.hex_d2.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0289
import Theorems.hex_ab.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0290
import Theorems.hex_85.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0291
import Theorems.hex_11.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0292
import Theorems.hex_e7.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0293
import Theorems.hex_cb.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0294
import Theorems.hex_c2.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0295
import Theorems.hex_57.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0296
import Theorems.hex_ca.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0297
import Theorems.hex_75.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0298
import Theorems.hex_9e.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0299
import Theorems.hex_18.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0300

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_s06` (blocks [51522500, 51523000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51522500 <= b) (hhi : b < 51523000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51522750 with h24 | h24
  · rcases Nat.lt_or_ge b 51522630 with h12 | h12
    · rcases Nat.lt_or_ge b 51522570 with h6 | h6
      · rcases Nat.lt_or_ge b 51522540 with h3 | h3
        · rcases Nat.lt_or_ge b 51522520 with h1 | h1
          · rcases Nat.lt_or_ge b 51522510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0251 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0252 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51522530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0253 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0254 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51522560 with h5 | h5
          · rcases Nat.lt_or_ge b 51522550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0255 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0256 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0257 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51522600 with h9 | h9
        · rcases Nat.lt_or_ge b 51522590 with h8 | h8
          · rcases Nat.lt_or_ge b 51522580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0258 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0259 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0260 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51522620 with h11 | h11
          · rcases Nat.lt_or_ge b 51522610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0261 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0262 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0263 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51522690 with h18 | h18
      · rcases Nat.lt_or_ge b 51522660 with h15 | h15
        · rcases Nat.lt_or_ge b 51522650 with h14 | h14
          · rcases Nat.lt_or_ge b 51522640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0264 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0265 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0266 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51522680 with h17 | h17
          · rcases Nat.lt_or_ge b 51522670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0267 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0268 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0269 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51522720 with h21 | h21
        · rcases Nat.lt_or_ge b 51522710 with h20 | h20
          · rcases Nat.lt_or_ge b 51522700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0270 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0271 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0272 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51522740 with h23 | h23
          · rcases Nat.lt_or_ge b 51522730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0273 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0274 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0275 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51522880 with h37 | h37
    · rcases Nat.lt_or_ge b 51522820 with h31 | h31
      · rcases Nat.lt_or_ge b 51522790 with h28 | h28
        · rcases Nat.lt_or_ge b 51522770 with h26 | h26
          · rcases Nat.lt_or_ge b 51522760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0276 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0277 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51522780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0278 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0279 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51522810 with h30 | h30
          · rcases Nat.lt_or_ge b 51522800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0280 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0281 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0282 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51522850 with h34 | h34
        · rcases Nat.lt_or_ge b 51522840 with h33 | h33
          · rcases Nat.lt_or_ge b 51522830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0283 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0284 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0285 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51522870 with h36 | h36
          · rcases Nat.lt_or_ge b 51522860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0286 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0287 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0288 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51522940 with h43 | h43
      · rcases Nat.lt_or_ge b 51522910 with h40 | h40
        · rcases Nat.lt_or_ge b 51522900 with h39 | h39
          · rcases Nat.lt_or_ge b 51522890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0289 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0290 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0291 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51522930 with h42 | h42
          · rcases Nat.lt_or_ge b 51522920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0292 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0293 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0294 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51522970 with h46 | h46
        · rcases Nat.lt_or_ge b 51522960 with h45 | h45
          · rcases Nat.lt_or_ge b 51522950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0295 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0296 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0297 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51522990 with h48 | h48
          · rcases Nat.lt_or_ge b 51522980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0298 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0299 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k0300 b hb (by omega) (by omega)
