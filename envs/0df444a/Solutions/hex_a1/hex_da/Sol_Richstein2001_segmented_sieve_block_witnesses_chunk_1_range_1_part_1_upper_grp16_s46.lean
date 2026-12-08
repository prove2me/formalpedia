-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_s46
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-08T09:25:20.221555+00:00
-- url     : https://prove2.me/submissions/05a98d4b-7aeb-4b12-8f92-7d3ee2963dc4

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_db.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2251
import Theorems.hex_33.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2252
import Theorems.hex_10.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2253
import Theorems.hex_6b.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2254
import Theorems.hex_c4.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2255
import Theorems.hex_87.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2256
import Theorems.hex_de.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2257
import Theorems.hex_c3.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2258
import Theorems.hex_26.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2259
import Theorems.hex_83.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2260
import Theorems.hex_df.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2261
import Theorems.hex_b9.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2262
import Theorems.hex_ec.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2263
import Theorems.hex_cf.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2264
import Theorems.hex_f0.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2265
import Theorems.hex_4d.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2266
import Theorems.hex_1c.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2267
import Theorems.hex_d9.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2268
import Theorems.hex_61.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2269
import Theorems.hex_73.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2270
import Theorems.hex_67.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2271
import Theorems.hex_b9.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2272
import Theorems.hex_d1.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2273
import Theorems.hex_18.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2274
import Theorems.hex_4c.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2275
import Theorems.hex_1f.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2276
import Theorems.hex_a1.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2277
import Theorems.hex_71.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2278
import Theorems.hex_bf.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2279
import Theorems.hex_25.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2280
import Theorems.hex_52.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2281
import Theorems.hex_1b.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2282
import Theorems.hex_32.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2283
import Theorems.hex_fc.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2284
import Theorems.hex_85.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2285
import Theorems.hex_e2.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2286
import Theorems.hex_6c.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2287
import Theorems.hex_d3.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2288
import Theorems.hex_05.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2289
import Theorems.hex_8f.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2290
import Theorems.hex_f7.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2291
import Theorems.hex_75.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2292
import Theorems.hex_80.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2293
import Theorems.hex_07.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2294
import Theorems.hex_46.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2295
import Theorems.hex_fd.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2296
import Theorems.hex_ad.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2297
import Theorems.hex_d5.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2298
import Theorems.hex_d2.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2299
import Theorems.hex_ac.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2300

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_s46` (blocks [50775000, 50775500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50775000 <= b) (hhi : b < 50775500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50775250 with h24 | h24
  · rcases Nat.lt_or_ge b 50775130 with h12 | h12
    · rcases Nat.lt_or_ge b 50775070 with h6 | h6
      · rcases Nat.lt_or_ge b 50775040 with h3 | h3
        · rcases Nat.lt_or_ge b 50775020 with h1 | h1
          · rcases Nat.lt_or_ge b 50775010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2251 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2252 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50775030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2253 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2254 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50775060 with h5 | h5
          · rcases Nat.lt_or_ge b 50775050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2255 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2256 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2257 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50775100 with h9 | h9
        · rcases Nat.lt_or_ge b 50775090 with h8 | h8
          · rcases Nat.lt_or_ge b 50775080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2258 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2259 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2260 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50775120 with h11 | h11
          · rcases Nat.lt_or_ge b 50775110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2261 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2262 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2263 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50775190 with h18 | h18
      · rcases Nat.lt_or_ge b 50775160 with h15 | h15
        · rcases Nat.lt_or_ge b 50775150 with h14 | h14
          · rcases Nat.lt_or_ge b 50775140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2264 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2265 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2266 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50775180 with h17 | h17
          · rcases Nat.lt_or_ge b 50775170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2267 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2268 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2269 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50775220 with h21 | h21
        · rcases Nat.lt_or_ge b 50775210 with h20 | h20
          · rcases Nat.lt_or_ge b 50775200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2270 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2271 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2272 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50775240 with h23 | h23
          · rcases Nat.lt_or_ge b 50775230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2273 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2274 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2275 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50775380 with h37 | h37
    · rcases Nat.lt_or_ge b 50775320 with h31 | h31
      · rcases Nat.lt_or_ge b 50775290 with h28 | h28
        · rcases Nat.lt_or_ge b 50775270 with h26 | h26
          · rcases Nat.lt_or_ge b 50775260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2276 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2277 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50775280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2278 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2279 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50775310 with h30 | h30
          · rcases Nat.lt_or_ge b 50775300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2280 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2281 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2282 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50775350 with h34 | h34
        · rcases Nat.lt_or_ge b 50775340 with h33 | h33
          · rcases Nat.lt_or_ge b 50775330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2283 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2284 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2285 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50775370 with h36 | h36
          · rcases Nat.lt_or_ge b 50775360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2286 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2287 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2288 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50775440 with h43 | h43
      · rcases Nat.lt_or_ge b 50775410 with h40 | h40
        · rcases Nat.lt_or_ge b 50775400 with h39 | h39
          · rcases Nat.lt_or_ge b 50775390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2289 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2290 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2291 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50775430 with h42 | h42
          · rcases Nat.lt_or_ge b 50775420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2292 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2293 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2294 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50775470 with h46 | h46
        · rcases Nat.lt_or_ge b 50775460 with h45 | h45
          · rcases Nat.lt_or_ge b 50775450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2295 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2296 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2297 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50775490 with h48 | h48
          · rcases Nat.lt_or_ge b 50775480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2298 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2299 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp16_k2300 b hb (by omega) (by omega)
