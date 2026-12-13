-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_s07
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-13T08:43:55.734913+00:00
-- url     : https://prove2.me/submissions/649ed833-289a-48c6-b7ce-2e43b49bb5a7

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_1b.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0301
import Theorems.hex_7a.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0302
import Theorems.hex_02.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0303
import Theorems.hex_d9.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0304
import Theorems.hex_ca.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0305
import Theorems.hex_a0.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0306
import Theorems.hex_7d.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0307
import Theorems.hex_a1.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0308
import Theorems.hex_32.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0309
import Theorems.hex_fb.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0310
import Theorems.hex_5f.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0311
import Theorems.hex_b2.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0312
import Theorems.hex_d5.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0313
import Theorems.hex_fb.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0314
import Theorems.hex_9c.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0315
import Theorems.hex_28.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0316
import Theorems.hex_1c.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0317
import Theorems.hex_b2.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0318
import Theorems.hex_c0.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0319
import Theorems.hex_a8.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0320
import Theorems.hex_2a.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0321
import Theorems.hex_8c.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0322
import Theorems.hex_df.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0323
import Theorems.hex_09.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0324
import Theorems.hex_f5.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0325
import Theorems.hex_26.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0326
import Theorems.hex_bb.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0327
import Theorems.hex_a5.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0328
import Theorems.hex_5c.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0329
import Theorems.hex_f7.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0330
import Theorems.hex_ba.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0331
import Theorems.hex_e5.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0332
import Theorems.hex_7d.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0333
import Theorems.hex_19.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0334
import Theorems.hex_6f.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0335
import Theorems.hex_a6.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0336
import Theorems.hex_64.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0337
import Theorems.hex_1b.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0338
import Theorems.hex_0e.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0339
import Theorems.hex_26.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0340
import Theorems.hex_09.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0341
import Theorems.hex_9e.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0342
import Theorems.hex_df.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0343
import Theorems.hex_e9.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0344
import Theorems.hex_79.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0345
import Theorems.hex_06.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0346
import Theorems.hex_cd.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0347
import Theorems.hex_dc.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0348
import Theorems.hex_28.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0349
import Theorems.hex_ca.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0350

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_s07` (blocks [51483000, 51483500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51483000 <= b) (hhi : b < 51483500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51483250 with h24 | h24
  · rcases Nat.lt_or_ge b 51483130 with h12 | h12
    · rcases Nat.lt_or_ge b 51483070 with h6 | h6
      · rcases Nat.lt_or_ge b 51483040 with h3 | h3
        · rcases Nat.lt_or_ge b 51483020 with h1 | h1
          · rcases Nat.lt_or_ge b 51483010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0301 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0302 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51483030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0303 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0304 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51483060 with h5 | h5
          · rcases Nat.lt_or_ge b 51483050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0305 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0306 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0307 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51483100 with h9 | h9
        · rcases Nat.lt_or_ge b 51483090 with h8 | h8
          · rcases Nat.lt_or_ge b 51483080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0308 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0309 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0310 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51483120 with h11 | h11
          · rcases Nat.lt_or_ge b 51483110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0311 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0312 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0313 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51483190 with h18 | h18
      · rcases Nat.lt_or_ge b 51483160 with h15 | h15
        · rcases Nat.lt_or_ge b 51483150 with h14 | h14
          · rcases Nat.lt_or_ge b 51483140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0314 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0315 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0316 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51483180 with h17 | h17
          · rcases Nat.lt_or_ge b 51483170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0317 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0318 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0319 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51483220 with h21 | h21
        · rcases Nat.lt_or_ge b 51483210 with h20 | h20
          · rcases Nat.lt_or_ge b 51483200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0320 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0321 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0322 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51483240 with h23 | h23
          · rcases Nat.lt_or_ge b 51483230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0323 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0324 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0325 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51483380 with h37 | h37
    · rcases Nat.lt_or_ge b 51483320 with h31 | h31
      · rcases Nat.lt_or_ge b 51483290 with h28 | h28
        · rcases Nat.lt_or_ge b 51483270 with h26 | h26
          · rcases Nat.lt_or_ge b 51483260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0326 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0327 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51483280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0328 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0329 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51483310 with h30 | h30
          · rcases Nat.lt_or_ge b 51483300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0330 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0331 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0332 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51483350 with h34 | h34
        · rcases Nat.lt_or_ge b 51483340 with h33 | h33
          · rcases Nat.lt_or_ge b 51483330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0333 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0334 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0335 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51483370 with h36 | h36
          · rcases Nat.lt_or_ge b 51483360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0336 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0337 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0338 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51483440 with h43 | h43
      · rcases Nat.lt_or_ge b 51483410 with h40 | h40
        · rcases Nat.lt_or_ge b 51483400 with h39 | h39
          · rcases Nat.lt_or_ge b 51483390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0339 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0340 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0341 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51483430 with h42 | h42
          · rcases Nat.lt_or_ge b 51483420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0342 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0343 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0344 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51483470 with h46 | h46
        · rcases Nat.lt_or_ge b 51483460 with h45 | h45
          · rcases Nat.lt_or_ge b 51483450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0345 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0346 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0347 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51483490 with h48 | h48
          · rcases Nat.lt_or_ge b 51483480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0348 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0349 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k0350 b hb (by omega) (by omega)
