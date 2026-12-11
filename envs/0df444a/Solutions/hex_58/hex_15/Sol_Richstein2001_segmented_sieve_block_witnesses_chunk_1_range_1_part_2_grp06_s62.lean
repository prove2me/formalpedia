-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s62
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-11T21:05:22.607313+00:00
-- url     : https://prove2.me/submissions/8343f85f-af0f-435c-837f-d8aad61aedc7

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_bf.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3051
import Theorems.hex_42.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3052
import Theorems.hex_72.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3053
import Theorems.hex_1b.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3054
import Theorems.hex_10.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3055
import Theorems.hex_64.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3056
import Theorems.hex_4b.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3057
import Theorems.hex_c3.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3058
import Theorems.hex_f9.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3059
import Theorems.hex_40.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3060
import Theorems.hex_a1.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3061
import Theorems.hex_38.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3062
import Theorems.hex_2a.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3063
import Theorems.hex_23.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3064
import Theorems.hex_3f.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3065
import Theorems.hex_6e.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3066
import Theorems.hex_98.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3067
import Theorems.hex_60.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3068
import Theorems.hex_65.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3069
import Theorems.hex_f6.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3070
import Theorems.hex_da.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3071
import Theorems.hex_ae.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3072
import Theorems.hex_0c.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3073
import Theorems.hex_d0.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3074
import Theorems.hex_99.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3075
import Theorems.hex_88.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3076
import Theorems.hex_ce.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3077
import Theorems.hex_a9.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3078
import Theorems.hex_52.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3079
import Theorems.hex_db.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3080
import Theorems.hex_79.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3081
import Theorems.hex_bf.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3082
import Theorems.hex_1f.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3083
import Theorems.hex_18.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3084
import Theorems.hex_68.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3085
import Theorems.hex_7e.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3086
import Theorems.hex_da.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3087
import Theorems.hex_ed.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3088
import Theorems.hex_69.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3089
import Theorems.hex_11.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3090
import Theorems.hex_8f.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3091
import Theorems.hex_e3.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3092
import Theorems.hex_06.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3093
import Theorems.hex_7d.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3094
import Theorems.hex_43.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3095
import Theorems.hex_ab.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3096
import Theorems.hex_57.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3097
import Theorems.hex_df.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3098
import Theorems.hex_3b.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3099
import Theorems.hex_e9.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3100

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s62` (blocks [51230500, 51231000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51230500 <= b) (hhi : b < 51231000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51230750 with h24 | h24
  · rcases Nat.lt_or_ge b 51230630 with h12 | h12
    · rcases Nat.lt_or_ge b 51230570 with h6 | h6
      · rcases Nat.lt_or_ge b 51230540 with h3 | h3
        · rcases Nat.lt_or_ge b 51230520 with h1 | h1
          · rcases Nat.lt_or_ge b 51230510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3051 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3052 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51230530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3053 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3054 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51230560 with h5 | h5
          · rcases Nat.lt_or_ge b 51230550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3055 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3056 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3057 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51230600 with h9 | h9
        · rcases Nat.lt_or_ge b 51230590 with h8 | h8
          · rcases Nat.lt_or_ge b 51230580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3058 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3059 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3060 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51230620 with h11 | h11
          · rcases Nat.lt_or_ge b 51230610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3061 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3062 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3063 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51230690 with h18 | h18
      · rcases Nat.lt_or_ge b 51230660 with h15 | h15
        · rcases Nat.lt_or_ge b 51230650 with h14 | h14
          · rcases Nat.lt_or_ge b 51230640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3064 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3065 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3066 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51230680 with h17 | h17
          · rcases Nat.lt_or_ge b 51230670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3067 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3068 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3069 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51230720 with h21 | h21
        · rcases Nat.lt_or_ge b 51230710 with h20 | h20
          · rcases Nat.lt_or_ge b 51230700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3070 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3071 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3072 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51230740 with h23 | h23
          · rcases Nat.lt_or_ge b 51230730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3073 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3074 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3075 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51230880 with h37 | h37
    · rcases Nat.lt_or_ge b 51230820 with h31 | h31
      · rcases Nat.lt_or_ge b 51230790 with h28 | h28
        · rcases Nat.lt_or_ge b 51230770 with h26 | h26
          · rcases Nat.lt_or_ge b 51230760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3076 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3077 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51230780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3078 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3079 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51230810 with h30 | h30
          · rcases Nat.lt_or_ge b 51230800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3080 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3081 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3082 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51230850 with h34 | h34
        · rcases Nat.lt_or_ge b 51230840 with h33 | h33
          · rcases Nat.lt_or_ge b 51230830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3083 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3084 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3085 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51230870 with h36 | h36
          · rcases Nat.lt_or_ge b 51230860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3086 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3087 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3088 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51230940 with h43 | h43
      · rcases Nat.lt_or_ge b 51230910 with h40 | h40
        · rcases Nat.lt_or_ge b 51230900 with h39 | h39
          · rcases Nat.lt_or_ge b 51230890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3089 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3090 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3091 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51230930 with h42 | h42
          · rcases Nat.lt_or_ge b 51230920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3092 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3093 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3094 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51230970 with h46 | h46
        · rcases Nat.lt_or_ge b 51230960 with h45 | h45
          · rcases Nat.lt_or_ge b 51230950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3095 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3096 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3097 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51230990 with h48 | h48
          · rcases Nat.lt_or_ge b 51230980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3098 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3099 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k3100 b hb (by omega) (by omega)
