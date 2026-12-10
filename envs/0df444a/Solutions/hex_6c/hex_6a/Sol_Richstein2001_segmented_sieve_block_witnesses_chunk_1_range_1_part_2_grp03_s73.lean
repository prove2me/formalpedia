-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_s73
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-10T08:20:25.999119+00:00
-- url     : https://prove2.me/submissions/095962d1-1975-454d-8fc1-cfd94d6b3703

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_28.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3601
import Theorems.hex_bf.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3602
import Theorems.hex_ae.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3603
import Theorems.hex_24.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3604
import Theorems.hex_18.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3605
import Theorems.hex_d4.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3606
import Theorems.hex_4b.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3607
import Theorems.hex_3c.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3608
import Theorems.hex_b1.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3609
import Theorems.hex_44.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3610
import Theorems.hex_ba.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3611
import Theorems.hex_66.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3612
import Theorems.hex_0b.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3613
import Theorems.hex_7b.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3614
import Theorems.hex_49.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3615
import Theorems.hex_43.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3616
import Theorems.hex_34.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3617
import Theorems.hex_0f.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3618
import Theorems.hex_53.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3619
import Theorems.hex_8e.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3620
import Theorems.hex_87.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3621
import Theorems.hex_8f.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3622
import Theorems.hex_e5.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3623
import Theorems.hex_49.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3624
import Theorems.hex_2f.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3625
import Theorems.hex_b8.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3626
import Theorems.hex_c9.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3627
import Theorems.hex_ab.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3628
import Theorems.hex_86.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3629
import Theorems.hex_fb.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3630
import Theorems.hex_0d.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3631
import Theorems.hex_2d.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3632
import Theorems.hex_c8.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3633
import Theorems.hex_8f.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3634
import Theorems.hex_e4.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3635
import Theorems.hex_7d.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3636
import Theorems.hex_26.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3637
import Theorems.hex_5c.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3638
import Theorems.hex_42.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3639
import Theorems.hex_b9.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3640
import Theorems.hex_de.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3641
import Theorems.hex_6a.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3642
import Theorems.hex_88.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3643
import Theorems.hex_42.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3644
import Theorems.hex_ef.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3645
import Theorems.hex_c6.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3646
import Theorems.hex_5b.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3647
import Theorems.hex_42.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3648
import Theorems.hex_f0.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3649
import Theorems.hex_fc.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3650

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_s73` (blocks [51116000, 51116500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51116000 <= b) (hhi : b < 51116500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51116250 with h24 | h24
  · rcases Nat.lt_or_ge b 51116130 with h12 | h12
    · rcases Nat.lt_or_ge b 51116070 with h6 | h6
      · rcases Nat.lt_or_ge b 51116040 with h3 | h3
        · rcases Nat.lt_or_ge b 51116020 with h1 | h1
          · rcases Nat.lt_or_ge b 51116010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3601 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3602 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51116030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3603 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3604 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51116060 with h5 | h5
          · rcases Nat.lt_or_ge b 51116050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3605 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3606 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3607 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51116100 with h9 | h9
        · rcases Nat.lt_or_ge b 51116090 with h8 | h8
          · rcases Nat.lt_or_ge b 51116080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3608 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3609 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3610 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51116120 with h11 | h11
          · rcases Nat.lt_or_ge b 51116110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3611 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3612 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3613 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51116190 with h18 | h18
      · rcases Nat.lt_or_ge b 51116160 with h15 | h15
        · rcases Nat.lt_or_ge b 51116150 with h14 | h14
          · rcases Nat.lt_or_ge b 51116140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3614 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3615 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3616 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51116180 with h17 | h17
          · rcases Nat.lt_or_ge b 51116170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3617 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3618 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3619 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51116220 with h21 | h21
        · rcases Nat.lt_or_ge b 51116210 with h20 | h20
          · rcases Nat.lt_or_ge b 51116200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3620 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3621 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3622 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51116240 with h23 | h23
          · rcases Nat.lt_or_ge b 51116230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3623 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3624 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3625 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51116380 with h37 | h37
    · rcases Nat.lt_or_ge b 51116320 with h31 | h31
      · rcases Nat.lt_or_ge b 51116290 with h28 | h28
        · rcases Nat.lt_or_ge b 51116270 with h26 | h26
          · rcases Nat.lt_or_ge b 51116260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3626 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3627 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51116280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3628 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3629 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51116310 with h30 | h30
          · rcases Nat.lt_or_ge b 51116300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3630 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3631 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3632 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51116350 with h34 | h34
        · rcases Nat.lt_or_ge b 51116340 with h33 | h33
          · rcases Nat.lt_or_ge b 51116330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3633 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3634 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3635 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51116370 with h36 | h36
          · rcases Nat.lt_or_ge b 51116360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3636 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3637 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3638 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51116440 with h43 | h43
      · rcases Nat.lt_or_ge b 51116410 with h40 | h40
        · rcases Nat.lt_or_ge b 51116400 with h39 | h39
          · rcases Nat.lt_or_ge b 51116390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3639 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3640 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3641 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51116430 with h42 | h42
          · rcases Nat.lt_or_ge b 51116420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3642 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3643 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3644 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51116470 with h46 | h46
        · rcases Nat.lt_or_ge b 51116460 with h45 | h45
          · rcases Nat.lt_or_ge b 51116450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3645 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3646 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3647 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51116490 with h48 | h48
          · rcases Nat.lt_or_ge b 51116480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3648 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3649 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3650 b hb (by omega) (by omega)
