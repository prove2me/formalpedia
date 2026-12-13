-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s59
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-12T23:39:52.409039+00:00
-- url     : https://prove2.me/submissions/1c2e7a36-e9bd-454b-b8f3-2c7db3c85bf9

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_28.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2901
import Theorems.hex_31.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2902
import Theorems.hex_b0.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2903
import Theorems.hex_6c.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2904
import Theorems.hex_c1.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2905
import Theorems.hex_51.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2906
import Theorems.hex_c1.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2907
import Theorems.hex_9d.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2908
import Theorems.hex_0b.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2909
import Theorems.hex_f7.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2910
import Theorems.hex_e1.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2911
import Theorems.hex_7d.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2912
import Theorems.hex_2d.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2913
import Theorems.hex_c1.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2914
import Theorems.hex_ae.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2915
import Theorems.hex_fe.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2916
import Theorems.hex_2e.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2917
import Theorems.hex_b7.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2918
import Theorems.hex_1e.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2919
import Theorems.hex_8b.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2920
import Theorems.hex_4d.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2921
import Theorems.hex_ef.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2922
import Theorems.hex_a7.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2923
import Theorems.hex_4c.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2924
import Theorems.hex_74.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2925
import Theorems.hex_dd.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2926
import Theorems.hex_e8.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2927
import Theorems.hex_c8.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2928
import Theorems.hex_69.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2929
import Theorems.hex_8b.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2930
import Theorems.hex_51.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2931
import Theorems.hex_c2.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2932
import Theorems.hex_0f.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2933
import Theorems.hex_2e.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2934
import Theorems.hex_01.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2935
import Theorems.hex_b8.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2936
import Theorems.hex_c7.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2937
import Theorems.hex_a7.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2938
import Theorems.hex_ab.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2939
import Theorems.hex_62.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2940
import Theorems.hex_5b.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2941
import Theorems.hex_0d.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2942
import Theorems.hex_28.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2943
import Theorems.hex_ad.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2944
import Theorems.hex_5d.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2945
import Theorems.hex_ff.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2946
import Theorems.hex_a1.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2947
import Theorems.hex_65.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2948
import Theorems.hex_14.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2949
import Theorems.hex_31.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2950

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s59` (blocks [51469000, 51469500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51469000 <= b) (hhi : b < 51469500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51469250 with h24 | h24
  · rcases Nat.lt_or_ge b 51469130 with h12 | h12
    · rcases Nat.lt_or_ge b 51469070 with h6 | h6
      · rcases Nat.lt_or_ge b 51469040 with h3 | h3
        · rcases Nat.lt_or_ge b 51469020 with h1 | h1
          · rcases Nat.lt_or_ge b 51469010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2901 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2902 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51469030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2903 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2904 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51469060 with h5 | h5
          · rcases Nat.lt_or_ge b 51469050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2905 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2906 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2907 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51469100 with h9 | h9
        · rcases Nat.lt_or_ge b 51469090 with h8 | h8
          · rcases Nat.lt_or_ge b 51469080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2908 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2909 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2910 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51469120 with h11 | h11
          · rcases Nat.lt_or_ge b 51469110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2911 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2912 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2913 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51469190 with h18 | h18
      · rcases Nat.lt_or_ge b 51469160 with h15 | h15
        · rcases Nat.lt_or_ge b 51469150 with h14 | h14
          · rcases Nat.lt_or_ge b 51469140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2914 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2915 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2916 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51469180 with h17 | h17
          · rcases Nat.lt_or_ge b 51469170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2917 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2918 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2919 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51469220 with h21 | h21
        · rcases Nat.lt_or_ge b 51469210 with h20 | h20
          · rcases Nat.lt_or_ge b 51469200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2920 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2921 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2922 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51469240 with h23 | h23
          · rcases Nat.lt_or_ge b 51469230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2923 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2924 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2925 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51469380 with h37 | h37
    · rcases Nat.lt_or_ge b 51469320 with h31 | h31
      · rcases Nat.lt_or_ge b 51469290 with h28 | h28
        · rcases Nat.lt_or_ge b 51469270 with h26 | h26
          · rcases Nat.lt_or_ge b 51469260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2926 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2927 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51469280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2928 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2929 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51469310 with h30 | h30
          · rcases Nat.lt_or_ge b 51469300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2930 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2931 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2932 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51469350 with h34 | h34
        · rcases Nat.lt_or_ge b 51469340 with h33 | h33
          · rcases Nat.lt_or_ge b 51469330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2933 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2934 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2935 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51469370 with h36 | h36
          · rcases Nat.lt_or_ge b 51469360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2936 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2937 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2938 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51469440 with h43 | h43
      · rcases Nat.lt_or_ge b 51469410 with h40 | h40
        · rcases Nat.lt_or_ge b 51469400 with h39 | h39
          · rcases Nat.lt_or_ge b 51469390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2939 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2940 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2941 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51469430 with h42 | h42
          · rcases Nat.lt_or_ge b 51469420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2942 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2943 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2944 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51469470 with h46 | h46
        · rcases Nat.lt_or_ge b 51469460 with h45 | h45
          · rcases Nat.lt_or_ge b 51469450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2945 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2946 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2947 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51469490 with h48 | h48
          · rcases Nat.lt_or_ge b 51469480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2948 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2949 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k2950 b hb (by omega) (by omega)
