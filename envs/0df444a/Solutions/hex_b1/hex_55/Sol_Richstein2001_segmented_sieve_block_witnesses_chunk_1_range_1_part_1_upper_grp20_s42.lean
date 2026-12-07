-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_s42
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-07T02:14:46.471058+00:00
-- url     : https://prove2.me/submissions/d5835546-f728-4f03-b4ab-5c9c7e85efd2

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_b5.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2051
import Theorems.hex_55.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2052
import Theorems.hex_b2.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2053
import Theorems.hex_28.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2054
import Theorems.hex_91.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2055
import Theorems.hex_3d.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2056
import Theorems.hex_94.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2057
import Theorems.hex_3b.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2058
import Theorems.hex_f9.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2059
import Theorems.hex_4d.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2060
import Theorems.hex_13.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2061
import Theorems.hex_71.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2062
import Theorems.hex_a8.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2063
import Theorems.hex_1e.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2064
import Theorems.hex_00.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2065
import Theorems.hex_24.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2066
import Theorems.hex_11.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2067
import Theorems.hex_d8.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2068
import Theorems.hex_83.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2069
import Theorems.hex_62.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2070
import Theorems.hex_ce.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2071
import Theorems.hex_7c.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2072
import Theorems.hex_da.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2073
import Theorems.hex_71.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2074
import Theorems.hex_fa.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2075
import Theorems.hex_c6.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2076
import Theorems.hex_79.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2077
import Theorems.hex_8a.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2078
import Theorems.hex_ac.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2079
import Theorems.hex_3e.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2080
import Theorems.hex_00.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2081
import Theorems.hex_1b.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2082
import Theorems.hex_03.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2083
import Theorems.hex_26.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2084
import Theorems.hex_87.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2085
import Theorems.hex_b7.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2086
import Theorems.hex_a9.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2087
import Theorems.hex_aa.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2088
import Theorems.hex_83.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2089
import Theorems.hex_26.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2090
import Theorems.hex_77.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2091
import Theorems.hex_7f.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2092
import Theorems.hex_4a.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2093
import Theorems.hex_38.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2094
import Theorems.hex_a3.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2095
import Theorems.hex_0e.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2096
import Theorems.hex_0f.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2097
import Theorems.hex_f0.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2098
import Theorems.hex_91.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2099
import Theorems.hex_4f.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2100

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_s42` (blocks [50971000, 50971500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50971000 <= b) (hhi : b < 50971500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50971250 with h24 | h24
  · rcases Nat.lt_or_ge b 50971130 with h12 | h12
    · rcases Nat.lt_or_ge b 50971070 with h6 | h6
      · rcases Nat.lt_or_ge b 50971040 with h3 | h3
        · rcases Nat.lt_or_ge b 50971020 with h1 | h1
          · rcases Nat.lt_or_ge b 50971010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2051 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2052 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50971030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2053 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2054 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50971060 with h5 | h5
          · rcases Nat.lt_or_ge b 50971050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2055 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2056 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2057 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50971100 with h9 | h9
        · rcases Nat.lt_or_ge b 50971090 with h8 | h8
          · rcases Nat.lt_or_ge b 50971080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2058 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2059 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2060 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50971120 with h11 | h11
          · rcases Nat.lt_or_ge b 50971110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2061 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2062 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2063 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50971190 with h18 | h18
      · rcases Nat.lt_or_ge b 50971160 with h15 | h15
        · rcases Nat.lt_or_ge b 50971150 with h14 | h14
          · rcases Nat.lt_or_ge b 50971140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2064 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2065 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2066 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50971180 with h17 | h17
          · rcases Nat.lt_or_ge b 50971170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2067 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2068 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2069 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50971220 with h21 | h21
        · rcases Nat.lt_or_ge b 50971210 with h20 | h20
          · rcases Nat.lt_or_ge b 50971200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2070 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2071 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2072 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50971240 with h23 | h23
          · rcases Nat.lt_or_ge b 50971230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2073 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2074 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2075 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50971380 with h37 | h37
    · rcases Nat.lt_or_ge b 50971320 with h31 | h31
      · rcases Nat.lt_or_ge b 50971290 with h28 | h28
        · rcases Nat.lt_or_ge b 50971270 with h26 | h26
          · rcases Nat.lt_or_ge b 50971260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2076 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2077 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50971280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2078 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2079 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50971310 with h30 | h30
          · rcases Nat.lt_or_ge b 50971300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2080 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2081 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2082 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50971350 with h34 | h34
        · rcases Nat.lt_or_ge b 50971340 with h33 | h33
          · rcases Nat.lt_or_ge b 50971330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2083 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2084 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2085 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50971370 with h36 | h36
          · rcases Nat.lt_or_ge b 50971360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2086 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2087 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2088 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50971440 with h43 | h43
      · rcases Nat.lt_or_ge b 50971410 with h40 | h40
        · rcases Nat.lt_or_ge b 50971400 with h39 | h39
          · rcases Nat.lt_or_ge b 50971390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2089 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2090 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2091 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50971430 with h42 | h42
          · rcases Nat.lt_or_ge b 50971420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2092 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2093 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2094 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50971470 with h46 | h46
        · rcases Nat.lt_or_ge b 50971460 with h45 | h45
          · rcases Nat.lt_or_ge b 50971450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2095 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2096 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2097 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50971490 with h48 | h48
          · rcases Nat.lt_or_ge b 50971480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2098 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2099 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k2100 b hb (by omega) (by omega)
