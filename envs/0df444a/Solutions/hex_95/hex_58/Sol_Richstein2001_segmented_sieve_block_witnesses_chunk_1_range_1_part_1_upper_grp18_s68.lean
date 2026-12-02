-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_s68
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-02T13:19:20.507+00:00
-- url     : https://prove2.me/submissions/95271c8a-55ad-4173-a146-d22f2a7229cd
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_11.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3351
import Theorems.hex_48.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3352
import Theorems.hex_57.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3353
import Theorems.hex_05.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3354
import Theorems.hex_8c.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3355
import Theorems.hex_58.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3356
import Theorems.hex_6e.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3357
import Theorems.hex_35.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3358
import Theorems.hex_c1.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3359
import Theorems.hex_74.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3360
import Theorems.hex_99.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3361
import Theorems.hex_3c.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3362
import Theorems.hex_de.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3363
import Theorems.hex_d6.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3364
import Theorems.hex_1a.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3365
import Theorems.hex_e0.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3366
import Theorems.hex_b0.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3367
import Theorems.hex_43.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3368
import Theorems.hex_dd.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3369
import Theorems.hex_62.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3370
import Theorems.hex_91.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3371
import Theorems.hex_e4.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3372
import Theorems.hex_4a.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3373
import Theorems.hex_74.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3374
import Theorems.hex_1f.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3375
import Theorems.hex_40.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3376
import Theorems.hex_ff.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3377
import Theorems.hex_ac.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3378
import Theorems.hex_27.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3379
import Theorems.hex_fa.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3380
import Theorems.hex_22.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3381
import Theorems.hex_c6.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3382
import Theorems.hex_8f.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3383
import Theorems.hex_17.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3384
import Theorems.hex_84.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3385
import Theorems.hex_06.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3386
import Theorems.hex_9e.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3387
import Theorems.hex_fe.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3388
import Theorems.hex_80.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3389
import Theorems.hex_fd.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3390
import Theorems.hex_e9.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3391
import Theorems.hex_86.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3392
import Theorems.hex_13.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3393
import Theorems.hex_49.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3394
import Theorems.hex_12.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3395
import Theorems.hex_89.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3396
import Theorems.hex_5d.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3397
import Theorems.hex_32.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3398
import Theorems.hex_aa.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3399
import Theorems.hex_06.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3400

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_s68` (blocks [50885000, 50885500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50885000 <= b) (hhi : b < 50885500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50885250 with h24 | h24
  · rcases Nat.lt_or_ge b 50885130 with h12 | h12
    · rcases Nat.lt_or_ge b 50885070 with h6 | h6
      · rcases Nat.lt_or_ge b 50885040 with h3 | h3
        · rcases Nat.lt_or_ge b 50885020 with h1 | h1
          · rcases Nat.lt_or_ge b 50885010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3351 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3352 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50885030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3353 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3354 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50885060 with h5 | h5
          · rcases Nat.lt_or_ge b 50885050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3355 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3356 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3357 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50885100 with h9 | h9
        · rcases Nat.lt_or_ge b 50885090 with h8 | h8
          · rcases Nat.lt_or_ge b 50885080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3358 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3359 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3360 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50885120 with h11 | h11
          · rcases Nat.lt_or_ge b 50885110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3361 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3362 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3363 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50885190 with h18 | h18
      · rcases Nat.lt_or_ge b 50885160 with h15 | h15
        · rcases Nat.lt_or_ge b 50885150 with h14 | h14
          · rcases Nat.lt_or_ge b 50885140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3364 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3365 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3366 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50885180 with h17 | h17
          · rcases Nat.lt_or_ge b 50885170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3367 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3368 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3369 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50885220 with h21 | h21
        · rcases Nat.lt_or_ge b 50885210 with h20 | h20
          · rcases Nat.lt_or_ge b 50885200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3370 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3371 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3372 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50885240 with h23 | h23
          · rcases Nat.lt_or_ge b 50885230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3373 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3374 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3375 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50885380 with h37 | h37
    · rcases Nat.lt_or_ge b 50885320 with h31 | h31
      · rcases Nat.lt_or_ge b 50885290 with h28 | h28
        · rcases Nat.lt_or_ge b 50885270 with h26 | h26
          · rcases Nat.lt_or_ge b 50885260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3376 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3377 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50885280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3378 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3379 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50885310 with h30 | h30
          · rcases Nat.lt_or_ge b 50885300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3380 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3381 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3382 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50885350 with h34 | h34
        · rcases Nat.lt_or_ge b 50885340 with h33 | h33
          · rcases Nat.lt_or_ge b 50885330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3383 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3384 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3385 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50885370 with h36 | h36
          · rcases Nat.lt_or_ge b 50885360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3386 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3387 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3388 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50885440 with h43 | h43
      · rcases Nat.lt_or_ge b 50885410 with h40 | h40
        · rcases Nat.lt_or_ge b 50885400 with h39 | h39
          · rcases Nat.lt_or_ge b 50885390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3389 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3390 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3391 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50885430 with h42 | h42
          · rcases Nat.lt_or_ge b 50885420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3392 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3393 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3394 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50885470 with h46 | h46
        · rcases Nat.lt_or_ge b 50885460 with h45 | h45
          · rcases Nat.lt_or_ge b 50885450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3395 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3396 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3397 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50885490 with h48 | h48
          · rcases Nat.lt_or_ge b 50885480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3398 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3399 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k3400 b hb (by omega) (by omega)
