-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_s32
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:43:02.415868+00:00
-- url     : https://prove2.me/submissions/4ebcef9a-2974-49f4-b850-0aa811cf41f7

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_7f.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1551
import Theorems.hex_32.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1552
import Theorems.hex_e5.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1553
import Theorems.hex_59.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1554
import Theorems.hex_2f.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1555
import Theorems.hex_43.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1556
import Theorems.hex_ea.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1557
import Theorems.hex_d9.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1558
import Theorems.hex_0f.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1559
import Theorems.hex_6e.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1560
import Theorems.hex_e2.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1561
import Theorems.hex_72.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1562
import Theorems.hex_7d.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1563
import Theorems.hex_1f.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1564
import Theorems.hex_3d.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1565
import Theorems.hex_2b.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1566
import Theorems.hex_28.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1567
import Theorems.hex_a2.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1568
import Theorems.hex_b6.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1569
import Theorems.hex_0d.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1570
import Theorems.hex_9a.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1571
import Theorems.hex_93.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1572
import Theorems.hex_e2.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1573
import Theorems.hex_29.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1574
import Theorems.hex_22.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1575
import Theorems.hex_c7.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1576
import Theorems.hex_98.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1577
import Theorems.hex_01.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1578
import Theorems.hex_a2.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1579
import Theorems.hex_12.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1580
import Theorems.hex_37.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1581
import Theorems.hex_97.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1582
import Theorems.hex_77.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1583
import Theorems.hex_a9.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1584
import Theorems.hex_52.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1585
import Theorems.hex_3d.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1586
import Theorems.hex_2b.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1587
import Theorems.hex_d7.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1588
import Theorems.hex_7a.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1589
import Theorems.hex_1c.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1590
import Theorems.hex_a9.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1591
import Theorems.hex_82.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1592
import Theorems.hex_10.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1593
import Theorems.hex_a0.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1594
import Theorems.hex_cd.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1595
import Theorems.hex_6f.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1596
import Theorems.hex_0a.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1597
import Theorems.hex_b0.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1598
import Theorems.hex_b7.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1599
import Theorems.hex_ef.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1600

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51655500 <= b) (hhi : b < 51656000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51655750 : b < 51655750 then
    if h_51655620 : b < 51655620 then
      if h_51655560 : b < 51655560 then
        if h_51655530 : b < 51655530 then
          if h_51655510 : b < 51655510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1551 b hb (by omega) (by omega)
          else
            if h_51655520 : b < 51655520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1552 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1553 b hb (by omega) (by omega)
        else
          if h_51655540 : b < 51655540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1554 b hb (by omega) (by omega)
          else
            if h_51655550 : b < 51655550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1555 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1556 b hb (by omega) (by omega)
      else
        if h_51655590 : b < 51655590 then
          if h_51655570 : b < 51655570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1557 b hb (by omega) (by omega)
          else
            if h_51655580 : b < 51655580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1558 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1559 b hb (by omega) (by omega)
        else
          if h_51655600 : b < 51655600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1560 b hb (by omega) (by omega)
          else
            if h_51655610 : b < 51655610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1561 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1562 b hb (by omega) (by omega)
    else
      if h_51655680 : b < 51655680 then
        if h_51655650 : b < 51655650 then
          if h_51655630 : b < 51655630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1563 b hb (by omega) (by omega)
          else
            if h_51655640 : b < 51655640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1564 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1565 b hb (by omega) (by omega)
        else
          if h_51655660 : b < 51655660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1566 b hb (by omega) (by omega)
          else
            if h_51655670 : b < 51655670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1567 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1568 b hb (by omega) (by omega)
      else
        if h_51655710 : b < 51655710 then
          if h_51655690 : b < 51655690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1569 b hb (by omega) (by omega)
          else
            if h_51655700 : b < 51655700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1570 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1571 b hb (by omega) (by omega)
        else
          if h_51655730 : b < 51655730 then
            if h_51655720 : b < 51655720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1572 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1573 b hb (by omega) (by omega)
          else
            if h_51655740 : b < 51655740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1574 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1575 b hb (by omega) (by omega)
  else
    if h_51655870 : b < 51655870 then
      if h_51655810 : b < 51655810 then
        if h_51655780 : b < 51655780 then
          if h_51655760 : b < 51655760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1576 b hb (by omega) (by omega)
          else
            if h_51655770 : b < 51655770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1577 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1578 b hb (by omega) (by omega)
        else
          if h_51655790 : b < 51655790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1579 b hb (by omega) (by omega)
          else
            if h_51655800 : b < 51655800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1580 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1581 b hb (by omega) (by omega)
      else
        if h_51655840 : b < 51655840 then
          if h_51655820 : b < 51655820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1582 b hb (by omega) (by omega)
          else
            if h_51655830 : b < 51655830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1583 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1584 b hb (by omega) (by omega)
        else
          if h_51655850 : b < 51655850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1585 b hb (by omega) (by omega)
          else
            if h_51655860 : b < 51655860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1586 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1587 b hb (by omega) (by omega)
    else
      if h_51655930 : b < 51655930 then
        if h_51655900 : b < 51655900 then
          if h_51655880 : b < 51655880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1588 b hb (by omega) (by omega)
          else
            if h_51655890 : b < 51655890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1589 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1590 b hb (by omega) (by omega)
        else
          if h_51655910 : b < 51655910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1591 b hb (by omega) (by omega)
          else
            if h_51655920 : b < 51655920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1592 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1593 b hb (by omega) (by omega)
      else
        if h_51655960 : b < 51655960 then
          if h_51655940 : b < 51655940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1594 b hb (by omega) (by omega)
          else
            if h_51655950 : b < 51655950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1595 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1596 b hb (by omega) (by omega)
        else
          if h_51655980 : b < 51655980 then
            if h_51655970 : b < 51655970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1597 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1598 b hb (by omega) (by omega)
          else
            if h_51655990 : b < 51655990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1599 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k1600 b hb (by omega) (by omega)
