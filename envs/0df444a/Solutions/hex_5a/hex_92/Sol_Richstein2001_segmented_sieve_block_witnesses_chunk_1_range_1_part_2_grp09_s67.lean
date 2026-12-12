-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_s67
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-12T22:39:22.989361+00:00
-- url     : https://prove2.me/submissions/f6ca4fad-c759-45ab-87ff-a7fe32ca30bd

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_77.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3301
import Theorems.hex_63.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3302
import Theorems.hex_3d.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3303
import Theorems.hex_06.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3304
import Theorems.hex_bf.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3305
import Theorems.hex_f8.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3306
import Theorems.hex_16.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3307
import Theorems.hex_f5.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3308
import Theorems.hex_3b.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3309
import Theorems.hex_ae.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3310
import Theorems.hex_21.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3311
import Theorems.hex_f6.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3312
import Theorems.hex_b6.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3313
import Theorems.hex_11.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3314
import Theorems.hex_3a.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3315
import Theorems.hex_b4.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3316
import Theorems.hex_79.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3317
import Theorems.hex_80.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3318
import Theorems.hex_42.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3319
import Theorems.hex_8a.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3320
import Theorems.hex_50.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3321
import Theorems.hex_19.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3322
import Theorems.hex_9b.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3323
import Theorems.hex_39.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3324
import Theorems.hex_04.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3325
import Theorems.hex_f8.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3326
import Theorems.hex_a4.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3327
import Theorems.hex_10.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3328
import Theorems.hex_d3.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3329
import Theorems.hex_fb.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3330
import Theorems.hex_82.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3331
import Theorems.hex_69.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3332
import Theorems.hex_57.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3333
import Theorems.hex_a3.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3334
import Theorems.hex_02.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3335
import Theorems.hex_38.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3336
import Theorems.hex_30.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3337
import Theorems.hex_54.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3338
import Theorems.hex_c9.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3339
import Theorems.hex_3c.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3340
import Theorems.hex_86.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3341
import Theorems.hex_8e.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3342
import Theorems.hex_51.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3343
import Theorems.hex_b9.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3344
import Theorems.hex_4c.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3345
import Theorems.hex_ff.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3346
import Theorems.hex_b8.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3347
import Theorems.hex_eb.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3348
import Theorems.hex_96.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3349
import Theorems.hex_ae.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3350

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_s67` (blocks [51353000, 51353500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51353000 <= b) (hhi : b < 51353500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51353250 with h24 | h24
  · rcases Nat.lt_or_ge b 51353130 with h12 | h12
    · rcases Nat.lt_or_ge b 51353070 with h6 | h6
      · rcases Nat.lt_or_ge b 51353040 with h3 | h3
        · rcases Nat.lt_or_ge b 51353020 with h1 | h1
          · rcases Nat.lt_or_ge b 51353010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3301 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3302 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51353030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3303 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3304 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51353060 with h5 | h5
          · rcases Nat.lt_or_ge b 51353050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3305 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3306 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3307 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51353100 with h9 | h9
        · rcases Nat.lt_or_ge b 51353090 with h8 | h8
          · rcases Nat.lt_or_ge b 51353080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3308 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3309 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3310 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51353120 with h11 | h11
          · rcases Nat.lt_or_ge b 51353110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3311 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3312 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3313 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51353190 with h18 | h18
      · rcases Nat.lt_or_ge b 51353160 with h15 | h15
        · rcases Nat.lt_or_ge b 51353150 with h14 | h14
          · rcases Nat.lt_or_ge b 51353140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3314 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3315 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3316 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51353180 with h17 | h17
          · rcases Nat.lt_or_ge b 51353170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3317 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3318 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3319 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51353220 with h21 | h21
        · rcases Nat.lt_or_ge b 51353210 with h20 | h20
          · rcases Nat.lt_or_ge b 51353200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3320 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3321 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3322 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51353240 with h23 | h23
          · rcases Nat.lt_or_ge b 51353230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3323 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3324 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3325 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51353380 with h37 | h37
    · rcases Nat.lt_or_ge b 51353320 with h31 | h31
      · rcases Nat.lt_or_ge b 51353290 with h28 | h28
        · rcases Nat.lt_or_ge b 51353270 with h26 | h26
          · rcases Nat.lt_or_ge b 51353260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3326 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3327 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51353280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3328 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3329 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51353310 with h30 | h30
          · rcases Nat.lt_or_ge b 51353300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3330 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3331 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3332 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51353350 with h34 | h34
        · rcases Nat.lt_or_ge b 51353340 with h33 | h33
          · rcases Nat.lt_or_ge b 51353330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3333 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3334 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3335 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51353370 with h36 | h36
          · rcases Nat.lt_or_ge b 51353360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3336 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3337 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3338 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51353440 with h43 | h43
      · rcases Nat.lt_or_ge b 51353410 with h40 | h40
        · rcases Nat.lt_or_ge b 51353400 with h39 | h39
          · rcases Nat.lt_or_ge b 51353390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3339 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3340 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3341 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51353430 with h42 | h42
          · rcases Nat.lt_or_ge b 51353420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3342 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3343 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3344 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51353470 with h46 | h46
        · rcases Nat.lt_or_ge b 51353460 with h45 | h45
          · rcases Nat.lt_or_ge b 51353450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3345 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3346 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3347 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51353490 with h48 | h48
          · rcases Nat.lt_or_ge b 51353480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3348 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3349 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp09_k3350 b hb (by omega) (by omega)
