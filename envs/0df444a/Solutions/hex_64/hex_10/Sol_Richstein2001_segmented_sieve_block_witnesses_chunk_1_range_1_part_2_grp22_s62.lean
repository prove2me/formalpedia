-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_s62
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-14T16:18:10.451916+00:00
-- url     : https://prove2.me/submissions/9012a482-40a7-467e-897f-2719f957c663

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_02.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3051
import Theorems.hex_e2.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3052
import Theorems.hex_7a.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3053
import Theorems.hex_79.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3054
import Theorems.hex_73.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3055
import Theorems.hex_b6.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3056
import Theorems.hex_e4.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3057
import Theorems.hex_33.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3058
import Theorems.hex_49.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3059
import Theorems.hex_52.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3060
import Theorems.hex_e7.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3061
import Theorems.hex_aa.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3062
import Theorems.hex_00.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3063
import Theorems.hex_66.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3064
import Theorems.hex_51.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3065
import Theorems.hex_37.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3066
import Theorems.hex_e1.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3067
import Theorems.hex_1d.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3068
import Theorems.hex_3c.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3069
import Theorems.hex_6b.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3070
import Theorems.hex_b4.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3071
import Theorems.hex_d6.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3072
import Theorems.hex_af.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3073
import Theorems.hex_c4.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3074
import Theorems.hex_fe.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3075
import Theorems.hex_3b.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3076
import Theorems.hex_4f.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3077
import Theorems.hex_28.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3078
import Theorems.hex_d1.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3079
import Theorems.hex_7f.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3080
import Theorems.hex_52.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3081
import Theorems.hex_f3.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3082
import Theorems.hex_67.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3083
import Theorems.hex_e3.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3084
import Theorems.hex_be.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3085
import Theorems.hex_c2.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3086
import Theorems.hex_a5.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3087
import Theorems.hex_c8.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3088
import Theorems.hex_98.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3089
import Theorems.hex_96.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3090
import Theorems.hex_4d.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3091
import Theorems.hex_34.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3092
import Theorems.hex_f5.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3093
import Theorems.hex_43.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3094
import Theorems.hex_c4.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3095
import Theorems.hex_73.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3096
import Theorems.hex_b4.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3097
import Theorems.hex_c5.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3098
import Theorems.hex_0e.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3099
import Theorems.hex_84.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3100

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_s62` (blocks [51870500, 51871000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51870500 <= b) (hhi : b < 51871000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51870750 with h24 | h24
  · rcases Nat.lt_or_ge b 51870630 with h12 | h12
    · rcases Nat.lt_or_ge b 51870570 with h6 | h6
      · rcases Nat.lt_or_ge b 51870540 with h3 | h3
        · rcases Nat.lt_or_ge b 51870520 with h1 | h1
          · rcases Nat.lt_or_ge b 51870510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3051 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3052 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51870530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3053 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3054 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51870560 with h5 | h5
          · rcases Nat.lt_or_ge b 51870550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3055 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3056 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3057 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51870600 with h9 | h9
        · rcases Nat.lt_or_ge b 51870590 with h8 | h8
          · rcases Nat.lt_or_ge b 51870580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3058 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3059 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3060 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51870620 with h11 | h11
          · rcases Nat.lt_or_ge b 51870610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3061 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3062 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3063 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51870690 with h18 | h18
      · rcases Nat.lt_or_ge b 51870660 with h15 | h15
        · rcases Nat.lt_or_ge b 51870650 with h14 | h14
          · rcases Nat.lt_or_ge b 51870640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3064 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3065 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3066 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51870680 with h17 | h17
          · rcases Nat.lt_or_ge b 51870670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3067 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3068 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3069 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51870720 with h21 | h21
        · rcases Nat.lt_or_ge b 51870710 with h20 | h20
          · rcases Nat.lt_or_ge b 51870700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3070 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3071 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3072 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51870740 with h23 | h23
          · rcases Nat.lt_or_ge b 51870730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3073 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3074 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3075 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51870880 with h37 | h37
    · rcases Nat.lt_or_ge b 51870820 with h31 | h31
      · rcases Nat.lt_or_ge b 51870790 with h28 | h28
        · rcases Nat.lt_or_ge b 51870770 with h26 | h26
          · rcases Nat.lt_or_ge b 51870760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3076 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3077 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51870780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3078 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3079 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51870810 with h30 | h30
          · rcases Nat.lt_or_ge b 51870800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3080 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3081 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3082 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51870850 with h34 | h34
        · rcases Nat.lt_or_ge b 51870840 with h33 | h33
          · rcases Nat.lt_or_ge b 51870830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3083 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3084 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3085 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51870870 with h36 | h36
          · rcases Nat.lt_or_ge b 51870860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3086 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3087 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3088 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51870940 with h43 | h43
      · rcases Nat.lt_or_ge b 51870910 with h40 | h40
        · rcases Nat.lt_or_ge b 51870900 with h39 | h39
          · rcases Nat.lt_or_ge b 51870890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3089 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3090 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3091 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51870930 with h42 | h42
          · rcases Nat.lt_or_ge b 51870920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3092 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3093 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3094 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51870970 with h46 | h46
        · rcases Nat.lt_or_ge b 51870960 with h45 | h45
          · rcases Nat.lt_or_ge b 51870950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3095 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3096 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3097 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51870990 with h48 | h48
          · rcases Nat.lt_or_ge b 51870980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3098 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3099 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3100 b hb (by omega) (by omega)
