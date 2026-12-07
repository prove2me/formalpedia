-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_s78
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-06T17:03:41.135359+00:00
-- url     : https://prove2.me/submissions/0997ace1-0c5d-45e9-897c-c273045af44a

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_fe.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3851
import Theorems.hex_6a.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3852
import Theorems.hex_65.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3853
import Theorems.hex_7c.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3854
import Theorems.hex_d5.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3855
import Theorems.hex_f6.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3856
import Theorems.hex_6f.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3857
import Theorems.hex_50.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3858
import Theorems.hex_d1.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3859
import Theorems.hex_bf.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3860
import Theorems.hex_39.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3861
import Theorems.hex_c7.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3862
import Theorems.hex_40.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3863
import Theorems.hex_35.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3864
import Theorems.hex_96.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3865
import Theorems.hex_41.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3866
import Theorems.hex_5e.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3867
import Theorems.hex_d9.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3868
import Theorems.hex_65.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3869
import Theorems.hex_0c.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3870
import Theorems.hex_b7.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3871
import Theorems.hex_d4.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3872
import Theorems.hex_55.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3873
import Theorems.hex_9c.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3874
import Theorems.hex_88.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3875
import Theorems.hex_79.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3876
import Theorems.hex_3a.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3877
import Theorems.hex_20.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3878
import Theorems.hex_f3.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3879
import Theorems.hex_b3.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3880
import Theorems.hex_db.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3881
import Theorems.hex_c4.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3882
import Theorems.hex_45.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3883
import Theorems.hex_96.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3884
import Theorems.hex_80.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3885
import Theorems.hex_68.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3886
import Theorems.hex_1e.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3887
import Theorems.hex_0a.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3888
import Theorems.hex_7f.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3889
import Theorems.hex_84.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3890
import Theorems.hex_75.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3891
import Theorems.hex_73.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3892
import Theorems.hex_d7.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3893
import Theorems.hex_7c.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3894
import Theorems.hex_0a.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3895
import Theorems.hex_81.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3896
import Theorems.hex_f0.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3897
import Theorems.hex_52.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3898
import Theorems.hex_6f.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3899
import Theorems.hex_a7.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3900

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_s78` (blocks [50741500, 50742000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50741500 <= b) (hhi : b < 50742000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50741750 with h24 | h24
  · rcases Nat.lt_or_ge b 50741630 with h12 | h12
    · rcases Nat.lt_or_ge b 50741570 with h6 | h6
      · rcases Nat.lt_or_ge b 50741540 with h3 | h3
        · rcases Nat.lt_or_ge b 50741520 with h1 | h1
          · rcases Nat.lt_or_ge b 50741510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3851 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3852 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50741530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3853 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3854 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50741560 with h5 | h5
          · rcases Nat.lt_or_ge b 50741550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3855 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3856 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3857 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50741600 with h9 | h9
        · rcases Nat.lt_or_ge b 50741590 with h8 | h8
          · rcases Nat.lt_or_ge b 50741580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3858 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3859 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3860 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50741620 with h11 | h11
          · rcases Nat.lt_or_ge b 50741610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3861 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3862 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3863 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50741690 with h18 | h18
      · rcases Nat.lt_or_ge b 50741660 with h15 | h15
        · rcases Nat.lt_or_ge b 50741650 with h14 | h14
          · rcases Nat.lt_or_ge b 50741640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3864 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3865 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3866 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50741680 with h17 | h17
          · rcases Nat.lt_or_ge b 50741670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3867 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3868 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3869 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50741720 with h21 | h21
        · rcases Nat.lt_or_ge b 50741710 with h20 | h20
          · rcases Nat.lt_or_ge b 50741700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3870 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3871 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3872 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50741740 with h23 | h23
          · rcases Nat.lt_or_ge b 50741730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3873 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3874 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3875 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50741880 with h37 | h37
    · rcases Nat.lt_or_ge b 50741820 with h31 | h31
      · rcases Nat.lt_or_ge b 50741790 with h28 | h28
        · rcases Nat.lt_or_ge b 50741770 with h26 | h26
          · rcases Nat.lt_or_ge b 50741760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3876 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3877 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50741780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3878 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3879 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50741810 with h30 | h30
          · rcases Nat.lt_or_ge b 50741800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3880 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3881 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3882 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50741850 with h34 | h34
        · rcases Nat.lt_or_ge b 50741840 with h33 | h33
          · rcases Nat.lt_or_ge b 50741830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3883 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3884 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3885 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50741870 with h36 | h36
          · rcases Nat.lt_or_ge b 50741860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3886 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3887 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3888 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50741940 with h43 | h43
      · rcases Nat.lt_or_ge b 50741910 with h40 | h40
        · rcases Nat.lt_or_ge b 50741900 with h39 | h39
          · rcases Nat.lt_or_ge b 50741890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3889 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3890 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3891 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50741930 with h42 | h42
          · rcases Nat.lt_or_ge b 50741920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3892 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3893 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3894 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50741970 with h46 | h46
        · rcases Nat.lt_or_ge b 50741960 with h45 | h45
          · rcases Nat.lt_or_ge b 50741950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3895 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3896 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3897 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50741990 with h48 | h48
          · rcases Nat.lt_or_ge b 50741980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3898 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3899 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp15_k3900 b hb (by omega) (by omega)
