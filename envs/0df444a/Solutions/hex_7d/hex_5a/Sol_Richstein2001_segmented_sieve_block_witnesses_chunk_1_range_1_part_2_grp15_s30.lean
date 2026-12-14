-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s30
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-14T02:36:05.357952+00:00
-- url     : https://prove2.me/submissions/147af857-1b09-4b60-8611-52cfa25fa190

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_b7.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1451
import Theorems.hex_d8.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1452
import Theorems.hex_40.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1453
import Theorems.hex_55.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1454
import Theorems.hex_6a.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1455
import Theorems.hex_e2.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1456
import Theorems.hex_5a.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1457
import Theorems.hex_f2.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1458
import Theorems.hex_71.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1459
import Theorems.hex_2d.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1460
import Theorems.hex_dd.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1461
import Theorems.hex_07.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1462
import Theorems.hex_18.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1463
import Theorems.hex_eb.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1464
import Theorems.hex_bd.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1465
import Theorems.hex_d6.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1466
import Theorems.hex_c8.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1467
import Theorems.hex_01.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1468
import Theorems.hex_f0.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1469
import Theorems.hex_26.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1470
import Theorems.hex_4b.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1471
import Theorems.hex_27.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1472
import Theorems.hex_e5.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1473
import Theorems.hex_9c.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1474
import Theorems.hex_21.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1475
import Theorems.hex_18.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1476
import Theorems.hex_ae.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1477
import Theorems.hex_15.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1478
import Theorems.hex_64.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1479
import Theorems.hex_00.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1480
import Theorems.hex_15.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1481
import Theorems.hex_5a.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1482
import Theorems.hex_05.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1483
import Theorems.hex_ba.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1484
import Theorems.hex_dd.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1485
import Theorems.hex_a8.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1486
import Theorems.hex_42.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1487
import Theorems.hex_6b.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1488
import Theorems.hex_00.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1489
import Theorems.hex_11.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1490
import Theorems.hex_ec.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1491
import Theorems.hex_e0.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1492
import Theorems.hex_ca.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1493
import Theorems.hex_df.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1494
import Theorems.hex_85.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1495
import Theorems.hex_a4.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1496
import Theorems.hex_39.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1497
import Theorems.hex_05.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1498
import Theorems.hex_e3.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1499
import Theorems.hex_c4.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1500

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s30` (blocks [51574500, 51575000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51574500 <= b) (hhi : b < 51575000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51574750 with h24 | h24
  · rcases Nat.lt_or_ge b 51574630 with h12 | h12
    · rcases Nat.lt_or_ge b 51574570 with h6 | h6
      · rcases Nat.lt_or_ge b 51574540 with h3 | h3
        · rcases Nat.lt_or_ge b 51574520 with h1 | h1
          · rcases Nat.lt_or_ge b 51574510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1451 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1452 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51574530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1453 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1454 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51574560 with h5 | h5
          · rcases Nat.lt_or_ge b 51574550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1455 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1456 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1457 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51574600 with h9 | h9
        · rcases Nat.lt_or_ge b 51574590 with h8 | h8
          · rcases Nat.lt_or_ge b 51574580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1458 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1459 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1460 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51574620 with h11 | h11
          · rcases Nat.lt_or_ge b 51574610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1461 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1462 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1463 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51574690 with h18 | h18
      · rcases Nat.lt_or_ge b 51574660 with h15 | h15
        · rcases Nat.lt_or_ge b 51574650 with h14 | h14
          · rcases Nat.lt_or_ge b 51574640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1464 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1465 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1466 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51574680 with h17 | h17
          · rcases Nat.lt_or_ge b 51574670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1467 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1468 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1469 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51574720 with h21 | h21
        · rcases Nat.lt_or_ge b 51574710 with h20 | h20
          · rcases Nat.lt_or_ge b 51574700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1470 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1471 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1472 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51574740 with h23 | h23
          · rcases Nat.lt_or_ge b 51574730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1473 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1474 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1475 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51574880 with h37 | h37
    · rcases Nat.lt_or_ge b 51574820 with h31 | h31
      · rcases Nat.lt_or_ge b 51574790 with h28 | h28
        · rcases Nat.lt_or_ge b 51574770 with h26 | h26
          · rcases Nat.lt_or_ge b 51574760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1476 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1477 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51574780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1478 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1479 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51574810 with h30 | h30
          · rcases Nat.lt_or_ge b 51574800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1480 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1481 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1482 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51574850 with h34 | h34
        · rcases Nat.lt_or_ge b 51574840 with h33 | h33
          · rcases Nat.lt_or_ge b 51574830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1483 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1484 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1485 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51574870 with h36 | h36
          · rcases Nat.lt_or_ge b 51574860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1486 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1487 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1488 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51574940 with h43 | h43
      · rcases Nat.lt_or_ge b 51574910 with h40 | h40
        · rcases Nat.lt_or_ge b 51574900 with h39 | h39
          · rcases Nat.lt_or_ge b 51574890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1489 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1490 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1491 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51574930 with h42 | h42
          · rcases Nat.lt_or_ge b 51574920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1492 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1493 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1494 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51574970 with h46 | h46
        · rcases Nat.lt_or_ge b 51574960 with h45 | h45
          · rcases Nat.lt_or_ge b 51574950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1495 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1496 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1497 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51574990 with h48 | h48
          · rcases Nat.lt_or_ge b 51574980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1498 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1499 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k1500 b hb (by omega) (by omega)
