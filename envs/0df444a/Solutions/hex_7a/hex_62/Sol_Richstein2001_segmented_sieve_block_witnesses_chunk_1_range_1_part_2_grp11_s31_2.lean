-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s31
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:20:50.949859+00:00
-- url     : https://prove2.me/submissions/40e2cfc6-99e3-4c17-a745-f031573507f8

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_e1.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1501
import Theorems.hex_a2.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1502
import Theorems.hex_59.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1503
import Theorems.hex_e0.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1504
import Theorems.hex_f8.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1505
import Theorems.hex_1b.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1506
import Theorems.hex_3c.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1507
import Theorems.hex_44.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1508
import Theorems.hex_b6.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1509
import Theorems.hex_d9.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1510
import Theorems.hex_46.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1511
import Theorems.hex_ed.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1512
import Theorems.hex_6e.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1513
import Theorems.hex_0e.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1514
import Theorems.hex_0b.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1515
import Theorems.hex_4f.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1516
import Theorems.hex_e5.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1517
import Theorems.hex_3c.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1518
import Theorems.hex_cb.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1519
import Theorems.hex_3a.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1520
import Theorems.hex_c8.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1521
import Theorems.hex_48.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1522
import Theorems.hex_a9.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1523
import Theorems.hex_8a.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1524
import Theorems.hex_63.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1525
import Theorems.hex_b7.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1526
import Theorems.hex_74.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1527
import Theorems.hex_d3.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1528
import Theorems.hex_d6.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1529
import Theorems.hex_de.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1530
import Theorems.hex_54.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1531
import Theorems.hex_90.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1532
import Theorems.hex_c4.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1533
import Theorems.hex_aa.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1534
import Theorems.hex_0e.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1535
import Theorems.hex_51.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1536
import Theorems.hex_20.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1537
import Theorems.hex_13.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1538
import Theorems.hex_66.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1539
import Theorems.hex_fc.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1540
import Theorems.hex_d8.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1541
import Theorems.hex_80.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1542
import Theorems.hex_43.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1543
import Theorems.hex_f5.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1544
import Theorems.hex_ff.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1545
import Theorems.hex_6d.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1546
import Theorems.hex_ff.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1547
import Theorems.hex_f2.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1548
import Theorems.hex_4a.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1549
import Theorems.hex_6c.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1550

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51415000 <= b) (hhi : b < 51415500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51415250 : b < 51415250 then
    if h_51415120 : b < 51415120 then
      if h_51415060 : b < 51415060 then
        if h_51415030 : b < 51415030 then
          if h_51415010 : b < 51415010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1501 b hb (by omega) (by omega)
          else
            if h_51415020 : b < 51415020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1502 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1503 b hb (by omega) (by omega)
        else
          if h_51415040 : b < 51415040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1504 b hb (by omega) (by omega)
          else
            if h_51415050 : b < 51415050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1505 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1506 b hb (by omega) (by omega)
      else
        if h_51415090 : b < 51415090 then
          if h_51415070 : b < 51415070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1507 b hb (by omega) (by omega)
          else
            if h_51415080 : b < 51415080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1508 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1509 b hb (by omega) (by omega)
        else
          if h_51415100 : b < 51415100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1510 b hb (by omega) (by omega)
          else
            if h_51415110 : b < 51415110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1511 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1512 b hb (by omega) (by omega)
    else
      if h_51415180 : b < 51415180 then
        if h_51415150 : b < 51415150 then
          if h_51415130 : b < 51415130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1513 b hb (by omega) (by omega)
          else
            if h_51415140 : b < 51415140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1514 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1515 b hb (by omega) (by omega)
        else
          if h_51415160 : b < 51415160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1516 b hb (by omega) (by omega)
          else
            if h_51415170 : b < 51415170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1517 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1518 b hb (by omega) (by omega)
      else
        if h_51415210 : b < 51415210 then
          if h_51415190 : b < 51415190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1519 b hb (by omega) (by omega)
          else
            if h_51415200 : b < 51415200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1520 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1521 b hb (by omega) (by omega)
        else
          if h_51415230 : b < 51415230 then
            if h_51415220 : b < 51415220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1522 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1523 b hb (by omega) (by omega)
          else
            if h_51415240 : b < 51415240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1524 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1525 b hb (by omega) (by omega)
  else
    if h_51415370 : b < 51415370 then
      if h_51415310 : b < 51415310 then
        if h_51415280 : b < 51415280 then
          if h_51415260 : b < 51415260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1526 b hb (by omega) (by omega)
          else
            if h_51415270 : b < 51415270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1527 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1528 b hb (by omega) (by omega)
        else
          if h_51415290 : b < 51415290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1529 b hb (by omega) (by omega)
          else
            if h_51415300 : b < 51415300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1530 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1531 b hb (by omega) (by omega)
      else
        if h_51415340 : b < 51415340 then
          if h_51415320 : b < 51415320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1532 b hb (by omega) (by omega)
          else
            if h_51415330 : b < 51415330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1533 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1534 b hb (by omega) (by omega)
        else
          if h_51415350 : b < 51415350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1535 b hb (by omega) (by omega)
          else
            if h_51415360 : b < 51415360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1536 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1537 b hb (by omega) (by omega)
    else
      if h_51415430 : b < 51415430 then
        if h_51415400 : b < 51415400 then
          if h_51415380 : b < 51415380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1538 b hb (by omega) (by omega)
          else
            if h_51415390 : b < 51415390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1539 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1540 b hb (by omega) (by omega)
        else
          if h_51415410 : b < 51415410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1541 b hb (by omega) (by omega)
          else
            if h_51415420 : b < 51415420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1542 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1543 b hb (by omega) (by omega)
      else
        if h_51415460 : b < 51415460 then
          if h_51415440 : b < 51415440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1544 b hb (by omega) (by omega)
          else
            if h_51415450 : b < 51415450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1545 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1546 b hb (by omega) (by omega)
        else
          if h_51415480 : b < 51415480 then
            if h_51415470 : b < 51415470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1547 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1548 b hb (by omega) (by omega)
          else
            if h_51415490 : b < 51415490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1549 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k1550 b hb (by omega) (by omega)
