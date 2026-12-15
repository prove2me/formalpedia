-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_s67
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-15T05:04:40.148825+00:00
-- url     : https://prove2.me/submissions/6bd30ada-2038-4d9b-978d-d360151e5c5b

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_d0.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3301
import Theorems.hex_b4.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3302
import Theorems.hex_2a.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3303
import Theorems.hex_e7.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3304
import Theorems.hex_1f.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3305
import Theorems.hex_ce.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3306
import Theorems.hex_08.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3307
import Theorems.hex_e7.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3308
import Theorems.hex_cb.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3309
import Theorems.hex_41.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3310
import Theorems.hex_43.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3311
import Theorems.hex_79.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3312
import Theorems.hex_be.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3313
import Theorems.hex_1c.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3314
import Theorems.hex_8b.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3315
import Theorems.hex_6a.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3316
import Theorems.hex_2d.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3317
import Theorems.hex_58.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3318
import Theorems.hex_2c.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3319
import Theorems.hex_6b.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3320
import Theorems.hex_5f.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3321
import Theorems.hex_34.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3322
import Theorems.hex_de.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3323
import Theorems.hex_80.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3324
import Theorems.hex_be.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3325
import Theorems.hex_bc.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3326
import Theorems.hex_db.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3327
import Theorems.hex_ff.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3328
import Theorems.hex_8d.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3329
import Theorems.hex_1b.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3330
import Theorems.hex_8f.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3331
import Theorems.hex_ac.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3332
import Theorems.hex_8e.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3333
import Theorems.hex_05.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3334
import Theorems.hex_ef.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3335
import Theorems.hex_a9.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3336
import Theorems.hex_d8.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3337
import Theorems.hex_06.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3338
import Theorems.hex_82.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3339
import Theorems.hex_7c.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3340
import Theorems.hex_d6.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3341
import Theorems.hex_61.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3342
import Theorems.hex_b8.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3343
import Theorems.hex_47.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3344
import Theorems.hex_ad.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3345
import Theorems.hex_f4.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3346
import Theorems.hex_18.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3347
import Theorems.hex_a9.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3348
import Theorems.hex_78.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3349
import Theorems.hex_2a.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3350

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_s67` (blocks [51993000, 51993500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51993000 <= b) (hhi : b < 51993500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51993250 with h24 | h24
  · rcases Nat.lt_or_ge b 51993130 with h12 | h12
    · rcases Nat.lt_or_ge b 51993070 with h6 | h6
      · rcases Nat.lt_or_ge b 51993040 with h3 | h3
        · rcases Nat.lt_or_ge b 51993020 with h1 | h1
          · rcases Nat.lt_or_ge b 51993010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3301 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3302 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51993030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3303 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3304 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51993060 with h5 | h5
          · rcases Nat.lt_or_ge b 51993050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3305 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3306 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3307 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51993100 with h9 | h9
        · rcases Nat.lt_or_ge b 51993090 with h8 | h8
          · rcases Nat.lt_or_ge b 51993080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3308 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3309 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3310 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51993120 with h11 | h11
          · rcases Nat.lt_or_ge b 51993110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3311 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3312 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3313 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51993190 with h18 | h18
      · rcases Nat.lt_or_ge b 51993160 with h15 | h15
        · rcases Nat.lt_or_ge b 51993150 with h14 | h14
          · rcases Nat.lt_or_ge b 51993140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3314 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3315 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3316 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51993180 with h17 | h17
          · rcases Nat.lt_or_ge b 51993170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3317 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3318 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3319 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51993220 with h21 | h21
        · rcases Nat.lt_or_ge b 51993210 with h20 | h20
          · rcases Nat.lt_or_ge b 51993200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3320 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3321 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3322 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51993240 with h23 | h23
          · rcases Nat.lt_or_ge b 51993230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3323 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3324 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3325 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51993380 with h37 | h37
    · rcases Nat.lt_or_ge b 51993320 with h31 | h31
      · rcases Nat.lt_or_ge b 51993290 with h28 | h28
        · rcases Nat.lt_or_ge b 51993270 with h26 | h26
          · rcases Nat.lt_or_ge b 51993260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3326 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3327 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51993280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3328 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3329 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51993310 with h30 | h30
          · rcases Nat.lt_or_ge b 51993300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3330 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3331 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3332 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51993350 with h34 | h34
        · rcases Nat.lt_or_ge b 51993340 with h33 | h33
          · rcases Nat.lt_or_ge b 51993330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3333 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3334 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3335 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51993370 with h36 | h36
          · rcases Nat.lt_or_ge b 51993360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3336 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3337 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3338 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51993440 with h43 | h43
      · rcases Nat.lt_or_ge b 51993410 with h40 | h40
        · rcases Nat.lt_or_ge b 51993400 with h39 | h39
          · rcases Nat.lt_or_ge b 51993390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3339 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3340 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3341 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51993430 with h42 | h42
          · rcases Nat.lt_or_ge b 51993420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3342 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3343 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3344 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51993470 with h46 | h46
        · rcases Nat.lt_or_ge b 51993460 with h45 | h45
          · rcases Nat.lt_or_ge b 51993450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3345 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3346 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3347 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51993490 with h48 | h48
          · rcases Nat.lt_or_ge b 51993480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3348 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3349 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k3350 b hb (by omega) (by omega)
