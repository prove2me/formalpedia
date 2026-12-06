-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_s43
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-06T00:02:06.294347+00:00
-- url     : https://prove2.me/submissions/38c8258b-7c7e-42ad-ab15-bec517702f7b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_1b.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2101
import Theorems.hex_89.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2102
import Theorems.hex_8b.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2103
import Theorems.hex_b6.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2104
import Theorems.hex_95.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2105
import Theorems.hex_65.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2106
import Theorems.hex_bb.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2107
import Theorems.hex_37.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2108
import Theorems.hex_81.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2109
import Theorems.hex_f7.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2110
import Theorems.hex_d1.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2111
import Theorems.hex_91.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2112
import Theorems.hex_93.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2113
import Theorems.hex_e9.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2114
import Theorems.hex_0b.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2115
import Theorems.hex_8b.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2116
import Theorems.hex_0f.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2117
import Theorems.hex_84.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2118
import Theorems.hex_d1.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2119
import Theorems.hex_30.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2120
import Theorems.hex_f5.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2121
import Theorems.hex_47.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2122
import Theorems.hex_78.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2123
import Theorems.hex_41.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2124
import Theorems.hex_5b.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2125
import Theorems.hex_5b.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2126
import Theorems.hex_b5.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2127
import Theorems.hex_c6.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2128
import Theorems.hex_df.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2129
import Theorems.hex_97.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2130
import Theorems.hex_ed.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2131
import Theorems.hex_4d.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2132
import Theorems.hex_5e.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2133
import Theorems.hex_40.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2134
import Theorems.hex_98.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2135
import Theorems.hex_dd.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2136
import Theorems.hex_b7.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2137
import Theorems.hex_32.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2138
import Theorems.hex_e9.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2139
import Theorems.hex_0d.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2140
import Theorems.hex_50.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2141
import Theorems.hex_39.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2142
import Theorems.hex_64.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2143
import Theorems.hex_9c.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2144
import Theorems.hex_42.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2145
import Theorems.hex_22.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2146
import Theorems.hex_c0.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2147
import Theorems.hex_33.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2148
import Theorems.hex_86.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2149
import Theorems.hex_27.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2150

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_s43` (blocks [50526000, 50526500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50526000 <= b) (hhi : b < 50526500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50526250 with h24 | h24
  · rcases Nat.lt_or_ge b 50526130 with h12 | h12
    · rcases Nat.lt_or_ge b 50526070 with h6 | h6
      · rcases Nat.lt_or_ge b 50526040 with h3 | h3
        · rcases Nat.lt_or_ge b 50526020 with h1 | h1
          · rcases Nat.lt_or_ge b 50526010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2101 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2102 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50526030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2103 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2104 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50526060 with h5 | h5
          · rcases Nat.lt_or_ge b 50526050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2105 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2106 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2107 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50526100 with h9 | h9
        · rcases Nat.lt_or_ge b 50526090 with h8 | h8
          · rcases Nat.lt_or_ge b 50526080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2108 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2109 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2110 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50526120 with h11 | h11
          · rcases Nat.lt_or_ge b 50526110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2111 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2112 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2113 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50526190 with h18 | h18
      · rcases Nat.lt_or_ge b 50526160 with h15 | h15
        · rcases Nat.lt_or_ge b 50526150 with h14 | h14
          · rcases Nat.lt_or_ge b 50526140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2114 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2115 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2116 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50526180 with h17 | h17
          · rcases Nat.lt_or_ge b 50526170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2117 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2118 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2119 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50526220 with h21 | h21
        · rcases Nat.lt_or_ge b 50526210 with h20 | h20
          · rcases Nat.lt_or_ge b 50526200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2120 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2121 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2122 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50526240 with h23 | h23
          · rcases Nat.lt_or_ge b 50526230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2123 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2124 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2125 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50526380 with h37 | h37
    · rcases Nat.lt_or_ge b 50526320 with h31 | h31
      · rcases Nat.lt_or_ge b 50526290 with h28 | h28
        · rcases Nat.lt_or_ge b 50526270 with h26 | h26
          · rcases Nat.lt_or_ge b 50526260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2126 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2127 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50526280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2128 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2129 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50526310 with h30 | h30
          · rcases Nat.lt_or_ge b 50526300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2130 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2131 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2132 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50526350 with h34 | h34
        · rcases Nat.lt_or_ge b 50526340 with h33 | h33
          · rcases Nat.lt_or_ge b 50526330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2133 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2134 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2135 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50526370 with h36 | h36
          · rcases Nat.lt_or_ge b 50526360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2136 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2137 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2138 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50526440 with h43 | h43
      · rcases Nat.lt_or_ge b 50526410 with h40 | h40
        · rcases Nat.lt_or_ge b 50526400 with h39 | h39
          · rcases Nat.lt_or_ge b 50526390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2139 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2140 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2141 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50526430 with h42 | h42
          · rcases Nat.lt_or_ge b 50526420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2142 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2143 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2144 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50526470 with h46 | h46
        · rcases Nat.lt_or_ge b 50526460 with h45 | h45
          · rcases Nat.lt_or_ge b 50526450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2145 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2146 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2147 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50526490 with h48 | h48
          · rcases Nat.lt_or_ge b 50526480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2148 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2149 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2150 b hb (by omega) (by omega)
