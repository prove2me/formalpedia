-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_s61
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-13T23:37:22.933224+00:00
-- url     : https://prove2.me/submissions/84d14087-940a-4ee6-878e-8f05c778bbe5

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_89.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3001
import Theorems.hex_12.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3002
import Theorems.hex_da.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3003
import Theorems.hex_00.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3004
import Theorems.hex_8d.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3005
import Theorems.hex_3c.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3006
import Theorems.hex_79.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3007
import Theorems.hex_68.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3008
import Theorems.hex_72.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3009
import Theorems.hex_68.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3010
import Theorems.hex_61.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3011
import Theorems.hex_af.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3012
import Theorems.hex_ba.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3013
import Theorems.hex_ed.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3014
import Theorems.hex_ff.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3015
import Theorems.hex_b7.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3016
import Theorems.hex_e2.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3017
import Theorems.hex_58.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3018
import Theorems.hex_84.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3019
import Theorems.hex_82.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3020
import Theorems.hex_d3.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3021
import Theorems.hex_50.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3022
import Theorems.hex_0f.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3023
import Theorems.hex_ba.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3024
import Theorems.hex_9f.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3025
import Theorems.hex_00.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3026
import Theorems.hex_aa.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3027
import Theorems.hex_34.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3028
import Theorems.hex_41.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3029
import Theorems.hex_b7.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3030
import Theorems.hex_77.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3031
import Theorems.hex_31.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3032
import Theorems.hex_d6.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3033
import Theorems.hex_23.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3034
import Theorems.hex_4e.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3035
import Theorems.hex_b9.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3036
import Theorems.hex_3b.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3037
import Theorems.hex_28.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3038
import Theorems.hex_0c.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3039
import Theorems.hex_2a.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3040
import Theorems.hex_17.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3041
import Theorems.hex_82.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3042
import Theorems.hex_d7.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3043
import Theorems.hex_3b.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3044
import Theorems.hex_54.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3045
import Theorems.hex_50.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3046
import Theorems.hex_ce.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3047
import Theorems.hex_99.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3048
import Theorems.hex_05.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3049
import Theorems.hex_16.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3050

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_s61` (blocks [51550000, 51550500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51550000 <= b) (hhi : b < 51550500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51550250 with h24 | h24
  · rcases Nat.lt_or_ge b 51550130 with h12 | h12
    · rcases Nat.lt_or_ge b 51550070 with h6 | h6
      · rcases Nat.lt_or_ge b 51550040 with h3 | h3
        · rcases Nat.lt_or_ge b 51550020 with h1 | h1
          · rcases Nat.lt_or_ge b 51550010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3001 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3002 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51550030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3003 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3004 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51550060 with h5 | h5
          · rcases Nat.lt_or_ge b 51550050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3005 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3006 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3007 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51550100 with h9 | h9
        · rcases Nat.lt_or_ge b 51550090 with h8 | h8
          · rcases Nat.lt_or_ge b 51550080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3008 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3009 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3010 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51550120 with h11 | h11
          · rcases Nat.lt_or_ge b 51550110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3011 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3012 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3013 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51550190 with h18 | h18
      · rcases Nat.lt_or_ge b 51550160 with h15 | h15
        · rcases Nat.lt_or_ge b 51550150 with h14 | h14
          · rcases Nat.lt_or_ge b 51550140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3014 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3015 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3016 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51550180 with h17 | h17
          · rcases Nat.lt_or_ge b 51550170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3017 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3018 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3019 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51550220 with h21 | h21
        · rcases Nat.lt_or_ge b 51550210 with h20 | h20
          · rcases Nat.lt_or_ge b 51550200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3020 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3021 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3022 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51550240 with h23 | h23
          · rcases Nat.lt_or_ge b 51550230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3023 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3024 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3025 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51550380 with h37 | h37
    · rcases Nat.lt_or_ge b 51550320 with h31 | h31
      · rcases Nat.lt_or_ge b 51550290 with h28 | h28
        · rcases Nat.lt_or_ge b 51550270 with h26 | h26
          · rcases Nat.lt_or_ge b 51550260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3026 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3027 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51550280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3028 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3029 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51550310 with h30 | h30
          · rcases Nat.lt_or_ge b 51550300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3030 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3031 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3032 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51550350 with h34 | h34
        · rcases Nat.lt_or_ge b 51550340 with h33 | h33
          · rcases Nat.lt_or_ge b 51550330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3033 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3034 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3035 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51550370 with h36 | h36
          · rcases Nat.lt_or_ge b 51550360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3036 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3037 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3038 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51550440 with h43 | h43
      · rcases Nat.lt_or_ge b 51550410 with h40 | h40
        · rcases Nat.lt_or_ge b 51550400 with h39 | h39
          · rcases Nat.lt_or_ge b 51550390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3039 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3040 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3041 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51550430 with h42 | h42
          · rcases Nat.lt_or_ge b 51550420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3042 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3043 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3044 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51550470 with h46 | h46
        · rcases Nat.lt_or_ge b 51550460 with h45 | h45
          · rcases Nat.lt_or_ge b 51550450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3045 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3046 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3047 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51550490 with h48 | h48
          · rcases Nat.lt_or_ge b 51550480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3048 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3049 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k3050 b hb (by omega) (by omega)
