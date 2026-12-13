-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_s31
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-13T19:49:01.787712+00:00
-- url     : https://prove2.me/submissions/098a1349-78c3-4e6e-8bce-02722f858e9e

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_9f.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1501
import Theorems.hex_fa.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1502
import Theorems.hex_37.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1503
import Theorems.hex_42.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1504
import Theorems.hex_60.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1505
import Theorems.hex_5f.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1506
import Theorems.hex_94.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1507
import Theorems.hex_43.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1508
import Theorems.hex_04.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1509
import Theorems.hex_b3.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1510
import Theorems.hex_6e.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1511
import Theorems.hex_4e.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1512
import Theorems.hex_ab.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1513
import Theorems.hex_ab.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1514
import Theorems.hex_31.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1515
import Theorems.hex_19.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1516
import Theorems.hex_23.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1517
import Theorems.hex_1b.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1518
import Theorems.hex_c7.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1519
import Theorems.hex_66.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1520
import Theorems.hex_75.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1521
import Theorems.hex_48.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1522
import Theorems.hex_cd.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1523
import Theorems.hex_c4.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1524
import Theorems.hex_0c.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1525
import Theorems.hex_da.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1526
import Theorems.hex_06.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1527
import Theorems.hex_49.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1528
import Theorems.hex_6c.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1529
import Theorems.hex_a4.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1530
import Theorems.hex_ca.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1531
import Theorems.hex_52.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1532
import Theorems.hex_3c.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1533
import Theorems.hex_39.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1534
import Theorems.hex_c5.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1535
import Theorems.hex_00.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1536
import Theorems.hex_44.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1537
import Theorems.hex_87.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1538
import Theorems.hex_ae.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1539
import Theorems.hex_13.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1540
import Theorems.hex_12.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1541
import Theorems.hex_50.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1542
import Theorems.hex_08.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1543
import Theorems.hex_1d.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1544
import Theorems.hex_94.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1545
import Theorems.hex_9e.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1546
import Theorems.hex_55.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1547
import Theorems.hex_ac.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1548
import Theorems.hex_65.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1549
import Theorems.hex_51.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1550

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_s31` (blocks [51535000, 51535500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51535000 <= b) (hhi : b < 51535500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51535250 with h24 | h24
  · rcases Nat.lt_or_ge b 51535130 with h12 | h12
    · rcases Nat.lt_or_ge b 51535070 with h6 | h6
      · rcases Nat.lt_or_ge b 51535040 with h3 | h3
        · rcases Nat.lt_or_ge b 51535020 with h1 | h1
          · rcases Nat.lt_or_ge b 51535010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1501 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1502 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51535030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1503 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1504 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51535060 with h5 | h5
          · rcases Nat.lt_or_ge b 51535050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1505 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1506 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1507 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51535100 with h9 | h9
        · rcases Nat.lt_or_ge b 51535090 with h8 | h8
          · rcases Nat.lt_or_ge b 51535080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1508 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1509 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1510 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51535120 with h11 | h11
          · rcases Nat.lt_or_ge b 51535110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1511 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1512 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1513 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51535190 with h18 | h18
      · rcases Nat.lt_or_ge b 51535160 with h15 | h15
        · rcases Nat.lt_or_ge b 51535150 with h14 | h14
          · rcases Nat.lt_or_ge b 51535140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1514 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1515 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1516 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51535180 with h17 | h17
          · rcases Nat.lt_or_ge b 51535170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1517 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1518 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1519 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51535220 with h21 | h21
        · rcases Nat.lt_or_ge b 51535210 with h20 | h20
          · rcases Nat.lt_or_ge b 51535200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1520 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1521 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1522 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51535240 with h23 | h23
          · rcases Nat.lt_or_ge b 51535230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1523 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1524 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1525 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51535380 with h37 | h37
    · rcases Nat.lt_or_ge b 51535320 with h31 | h31
      · rcases Nat.lt_or_ge b 51535290 with h28 | h28
        · rcases Nat.lt_or_ge b 51535270 with h26 | h26
          · rcases Nat.lt_or_ge b 51535260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1526 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1527 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51535280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1528 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1529 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51535310 with h30 | h30
          · rcases Nat.lt_or_ge b 51535300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1530 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1531 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1532 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51535350 with h34 | h34
        · rcases Nat.lt_or_ge b 51535340 with h33 | h33
          · rcases Nat.lt_or_ge b 51535330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1533 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1534 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1535 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51535370 with h36 | h36
          · rcases Nat.lt_or_ge b 51535360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1536 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1537 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1538 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51535440 with h43 | h43
      · rcases Nat.lt_or_ge b 51535410 with h40 | h40
        · rcases Nat.lt_or_ge b 51535400 with h39 | h39
          · rcases Nat.lt_or_ge b 51535390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1539 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1540 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1541 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51535430 with h42 | h42
          · rcases Nat.lt_or_ge b 51535420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1542 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1543 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1544 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51535470 with h46 | h46
        · rcases Nat.lt_or_ge b 51535460 with h45 | h45
          · rcases Nat.lt_or_ge b 51535450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1545 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1546 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1547 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51535490 with h48 | h48
          · rcases Nat.lt_or_ge b 51535480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1548 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1549 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k1550 b hb (by omega) (by omega)
