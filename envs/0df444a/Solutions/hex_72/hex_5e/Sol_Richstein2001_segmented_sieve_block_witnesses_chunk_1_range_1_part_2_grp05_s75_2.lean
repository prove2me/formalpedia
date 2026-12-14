-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_s75
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:00:56.511103+00:00
-- url     : https://prove2.me/submissions/e15552fc-8477-434b-af81-c3a41161dab7

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_73.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3701
import Theorems.hex_06.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3702
import Theorems.hex_21.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3703
import Theorems.hex_28.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3704
import Theorems.hex_a2.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3705
import Theorems.hex_7f.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3706
import Theorems.hex_49.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3707
import Theorems.hex_c9.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3708
import Theorems.hex_7b.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3709
import Theorems.hex_76.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3710
import Theorems.hex_44.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3711
import Theorems.hex_9a.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3712
import Theorems.hex_9e.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3713
import Theorems.hex_11.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3714
import Theorems.hex_14.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3715
import Theorems.hex_c5.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3716
import Theorems.hex_b5.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3717
import Theorems.hex_95.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3718
import Theorems.hex_4c.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3719
import Theorems.hex_c6.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3720
import Theorems.hex_22.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3721
import Theorems.hex_ec.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3722
import Theorems.hex_d4.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3723
import Theorems.hex_86.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3724
import Theorems.hex_33.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3725
import Theorems.hex_4f.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3726
import Theorems.hex_62.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3727
import Theorems.hex_4c.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3728
import Theorems.hex_94.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3729
import Theorems.hex_f1.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3730
import Theorems.hex_5e.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3731
import Theorems.hex_87.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3732
import Theorems.hex_9a.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3733
import Theorems.hex_84.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3734
import Theorems.hex_6b.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3735
import Theorems.hex_2a.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3736
import Theorems.hex_42.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3737
import Theorems.hex_d8.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3738
import Theorems.hex_c5.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3739
import Theorems.hex_80.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3740
import Theorems.hex_2e.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3741
import Theorems.hex_b4.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3742
import Theorems.hex_12.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3743
import Theorems.hex_92.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3744
import Theorems.hex_be.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3745
import Theorems.hex_b0.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3746
import Theorems.hex_aa.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3747
import Theorems.hex_c2.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3748
import Theorems.hex_6c.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3749
import Theorems.hex_99.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3750

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51197000 <= b) (hhi : b < 51197500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51197250 : b < 51197250 then
    if h_51197120 : b < 51197120 then
      if h_51197060 : b < 51197060 then
        if h_51197030 : b < 51197030 then
          if h_51197010 : b < 51197010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3701 b hb (by omega) (by omega)
          else
            if h_51197020 : b < 51197020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3702 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3703 b hb (by omega) (by omega)
        else
          if h_51197040 : b < 51197040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3704 b hb (by omega) (by omega)
          else
            if h_51197050 : b < 51197050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3705 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3706 b hb (by omega) (by omega)
      else
        if h_51197090 : b < 51197090 then
          if h_51197070 : b < 51197070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3707 b hb (by omega) (by omega)
          else
            if h_51197080 : b < 51197080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3708 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3709 b hb (by omega) (by omega)
        else
          if h_51197100 : b < 51197100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3710 b hb (by omega) (by omega)
          else
            if h_51197110 : b < 51197110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3711 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3712 b hb (by omega) (by omega)
    else
      if h_51197180 : b < 51197180 then
        if h_51197150 : b < 51197150 then
          if h_51197130 : b < 51197130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3713 b hb (by omega) (by omega)
          else
            if h_51197140 : b < 51197140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3714 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3715 b hb (by omega) (by omega)
        else
          if h_51197160 : b < 51197160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3716 b hb (by omega) (by omega)
          else
            if h_51197170 : b < 51197170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3717 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3718 b hb (by omega) (by omega)
      else
        if h_51197210 : b < 51197210 then
          if h_51197190 : b < 51197190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3719 b hb (by omega) (by omega)
          else
            if h_51197200 : b < 51197200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3720 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3721 b hb (by omega) (by omega)
        else
          if h_51197230 : b < 51197230 then
            if h_51197220 : b < 51197220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3722 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3723 b hb (by omega) (by omega)
          else
            if h_51197240 : b < 51197240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3724 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3725 b hb (by omega) (by omega)
  else
    if h_51197370 : b < 51197370 then
      if h_51197310 : b < 51197310 then
        if h_51197280 : b < 51197280 then
          if h_51197260 : b < 51197260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3726 b hb (by omega) (by omega)
          else
            if h_51197270 : b < 51197270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3727 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3728 b hb (by omega) (by omega)
        else
          if h_51197290 : b < 51197290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3729 b hb (by omega) (by omega)
          else
            if h_51197300 : b < 51197300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3730 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3731 b hb (by omega) (by omega)
      else
        if h_51197340 : b < 51197340 then
          if h_51197320 : b < 51197320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3732 b hb (by omega) (by omega)
          else
            if h_51197330 : b < 51197330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3733 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3734 b hb (by omega) (by omega)
        else
          if h_51197350 : b < 51197350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3735 b hb (by omega) (by omega)
          else
            if h_51197360 : b < 51197360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3736 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3737 b hb (by omega) (by omega)
    else
      if h_51197430 : b < 51197430 then
        if h_51197400 : b < 51197400 then
          if h_51197380 : b < 51197380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3738 b hb (by omega) (by omega)
          else
            if h_51197390 : b < 51197390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3739 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3740 b hb (by omega) (by omega)
        else
          if h_51197410 : b < 51197410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3741 b hb (by omega) (by omega)
          else
            if h_51197420 : b < 51197420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3742 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3743 b hb (by omega) (by omega)
      else
        if h_51197460 : b < 51197460 then
          if h_51197440 : b < 51197440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3744 b hb (by omega) (by omega)
          else
            if h_51197450 : b < 51197450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3745 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3746 b hb (by omega) (by omega)
        else
          if h_51197480 : b < 51197480 then
            if h_51197470 : b < 51197470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3747 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3748 b hb (by omega) (by omega)
          else
            if h_51197490 : b < 51197490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3749 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3750 b hb (by omega) (by omega)
