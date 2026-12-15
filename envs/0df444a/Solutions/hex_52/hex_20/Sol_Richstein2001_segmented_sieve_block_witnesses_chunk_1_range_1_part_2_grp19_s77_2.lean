-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s77
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:52:44.318034+00:00
-- url     : https://prove2.me/submissions/a78f4cf8-9861-45f9-93e3-c0b6ce5f73b8

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_9d.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3801
import Theorems.hex_14.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3802
import Theorems.hex_34.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3803
import Theorems.hex_c5.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3804
import Theorems.hex_89.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3805
import Theorems.hex_c8.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3806
import Theorems.hex_5f.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3807
import Theorems.hex_7f.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3808
import Theorems.hex_4f.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3809
import Theorems.hex_54.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3810
import Theorems.hex_14.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3811
import Theorems.hex_e3.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3812
import Theorems.hex_ef.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3813
import Theorems.hex_3f.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3814
import Theorems.hex_7e.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3815
import Theorems.hex_e6.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3816
import Theorems.hex_9e.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3817
import Theorems.hex_19.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3818
import Theorems.hex_a4.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3819
import Theorems.hex_b2.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3820
import Theorems.hex_77.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3821
import Theorems.hex_23.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3822
import Theorems.hex_9e.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3823
import Theorems.hex_23.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3824
import Theorems.hex_8c.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3825
import Theorems.hex_15.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3826
import Theorems.hex_ef.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3827
import Theorems.hex_03.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3828
import Theorems.hex_b1.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3829
import Theorems.hex_de.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3830
import Theorems.hex_18.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3831
import Theorems.hex_23.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3832
import Theorems.hex_b2.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3833
import Theorems.hex_ac.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3834
import Theorems.hex_86.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3835
import Theorems.hex_b3.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3836
import Theorems.hex_d9.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3837
import Theorems.hex_c4.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3838
import Theorems.hex_f2.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3839
import Theorems.hex_bc.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3840
import Theorems.hex_2a.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3841
import Theorems.hex_ca.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3842
import Theorems.hex_29.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3843
import Theorems.hex_7e.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3844
import Theorems.hex_29.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3845
import Theorems.hex_99.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3846
import Theorems.hex_41.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3847
import Theorems.hex_6b.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3848
import Theorems.hex_cf.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3849
import Theorems.hex_21.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3850

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51758000 <= b) (hhi : b < 51758500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51758250 : b < 51758250 then
    if h_51758120 : b < 51758120 then
      if h_51758060 : b < 51758060 then
        if h_51758030 : b < 51758030 then
          if h_51758010 : b < 51758010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3801 b hb (by omega) (by omega)
          else
            if h_51758020 : b < 51758020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3802 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3803 b hb (by omega) (by omega)
        else
          if h_51758040 : b < 51758040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3804 b hb (by omega) (by omega)
          else
            if h_51758050 : b < 51758050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3805 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3806 b hb (by omega) (by omega)
      else
        if h_51758090 : b < 51758090 then
          if h_51758070 : b < 51758070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3807 b hb (by omega) (by omega)
          else
            if h_51758080 : b < 51758080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3808 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3809 b hb (by omega) (by omega)
        else
          if h_51758100 : b < 51758100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3810 b hb (by omega) (by omega)
          else
            if h_51758110 : b < 51758110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3811 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3812 b hb (by omega) (by omega)
    else
      if h_51758180 : b < 51758180 then
        if h_51758150 : b < 51758150 then
          if h_51758130 : b < 51758130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3813 b hb (by omega) (by omega)
          else
            if h_51758140 : b < 51758140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3814 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3815 b hb (by omega) (by omega)
        else
          if h_51758160 : b < 51758160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3816 b hb (by omega) (by omega)
          else
            if h_51758170 : b < 51758170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3817 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3818 b hb (by omega) (by omega)
      else
        if h_51758210 : b < 51758210 then
          if h_51758190 : b < 51758190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3819 b hb (by omega) (by omega)
          else
            if h_51758200 : b < 51758200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3820 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3821 b hb (by omega) (by omega)
        else
          if h_51758230 : b < 51758230 then
            if h_51758220 : b < 51758220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3822 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3823 b hb (by omega) (by omega)
          else
            if h_51758240 : b < 51758240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3824 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3825 b hb (by omega) (by omega)
  else
    if h_51758370 : b < 51758370 then
      if h_51758310 : b < 51758310 then
        if h_51758280 : b < 51758280 then
          if h_51758260 : b < 51758260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3826 b hb (by omega) (by omega)
          else
            if h_51758270 : b < 51758270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3827 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3828 b hb (by omega) (by omega)
        else
          if h_51758290 : b < 51758290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3829 b hb (by omega) (by omega)
          else
            if h_51758300 : b < 51758300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3830 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3831 b hb (by omega) (by omega)
      else
        if h_51758340 : b < 51758340 then
          if h_51758320 : b < 51758320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3832 b hb (by omega) (by omega)
          else
            if h_51758330 : b < 51758330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3833 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3834 b hb (by omega) (by omega)
        else
          if h_51758350 : b < 51758350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3835 b hb (by omega) (by omega)
          else
            if h_51758360 : b < 51758360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3836 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3837 b hb (by omega) (by omega)
    else
      if h_51758430 : b < 51758430 then
        if h_51758400 : b < 51758400 then
          if h_51758380 : b < 51758380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3838 b hb (by omega) (by omega)
          else
            if h_51758390 : b < 51758390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3839 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3840 b hb (by omega) (by omega)
        else
          if h_51758410 : b < 51758410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3841 b hb (by omega) (by omega)
          else
            if h_51758420 : b < 51758420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3842 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3843 b hb (by omega) (by omega)
      else
        if h_51758460 : b < 51758460 then
          if h_51758440 : b < 51758440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3844 b hb (by omega) (by omega)
          else
            if h_51758450 : b < 51758450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3845 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3846 b hb (by omega) (by omega)
        else
          if h_51758480 : b < 51758480 then
            if h_51758470 : b < 51758470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3847 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3848 b hb (by omega) (by omega)
          else
            if h_51758490 : b < 51758490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3849 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k3850 b hb (by omega) (by omega)
