-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s45
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:53:55.663365+00:00
-- url     : https://prove2.me/submissions/afcc6f4a-cb63-47fe-b9dc-addade6ed9f4

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_31.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2201
import Theorems.hex_9e.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2202
import Theorems.hex_83.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2203
import Theorems.hex_51.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2204
import Theorems.hex_53.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2205
import Theorems.hex_a1.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2206
import Theorems.hex_d1.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2207
import Theorems.hex_bf.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2208
import Theorems.hex_2b.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2209
import Theorems.hex_80.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2210
import Theorems.hex_13.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2211
import Theorems.hex_a2.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2212
import Theorems.hex_6e.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2213
import Theorems.hex_85.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2214
import Theorems.hex_90.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2215
import Theorems.hex_de.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2216
import Theorems.hex_9e.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2217
import Theorems.hex_24.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2218
import Theorems.hex_f5.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2219
import Theorems.hex_b8.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2220
import Theorems.hex_92.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2221
import Theorems.hex_6e.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2222
import Theorems.hex_46.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2223
import Theorems.hex_34.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2224
import Theorems.hex_e4.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2225
import Theorems.hex_9c.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2226
import Theorems.hex_c6.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2227
import Theorems.hex_05.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2228
import Theorems.hex_c6.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2229
import Theorems.hex_35.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2230
import Theorems.hex_ce.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2231
import Theorems.hex_84.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2232
import Theorems.hex_92.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2233
import Theorems.hex_2b.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2234
import Theorems.hex_9d.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2235
import Theorems.hex_6e.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2236
import Theorems.hex_8a.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2237
import Theorems.hex_2b.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2238
import Theorems.hex_b8.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2239
import Theorems.hex_de.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2240
import Theorems.hex_d8.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2241
import Theorems.hex_c0.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2242
import Theorems.hex_66.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2243
import Theorems.hex_4c.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2244
import Theorems.hex_d3.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2245
import Theorems.hex_e2.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2246
import Theorems.hex_86.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2247
import Theorems.hex_7f.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2248
import Theorems.hex_d6.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2249
import Theorems.hex_be.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2250

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51742000 <= b) (hhi : b < 51742500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51742250 : b < 51742250 then
    if h_51742120 : b < 51742120 then
      if h_51742060 : b < 51742060 then
        if h_51742030 : b < 51742030 then
          if h_51742010 : b < 51742010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2201 b hb (by omega) (by omega)
          else
            if h_51742020 : b < 51742020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2202 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2203 b hb (by omega) (by omega)
        else
          if h_51742040 : b < 51742040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2204 b hb (by omega) (by omega)
          else
            if h_51742050 : b < 51742050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2205 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2206 b hb (by omega) (by omega)
      else
        if h_51742090 : b < 51742090 then
          if h_51742070 : b < 51742070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2207 b hb (by omega) (by omega)
          else
            if h_51742080 : b < 51742080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2208 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2209 b hb (by omega) (by omega)
        else
          if h_51742100 : b < 51742100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2210 b hb (by omega) (by omega)
          else
            if h_51742110 : b < 51742110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2211 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2212 b hb (by omega) (by omega)
    else
      if h_51742180 : b < 51742180 then
        if h_51742150 : b < 51742150 then
          if h_51742130 : b < 51742130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2213 b hb (by omega) (by omega)
          else
            if h_51742140 : b < 51742140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2214 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2215 b hb (by omega) (by omega)
        else
          if h_51742160 : b < 51742160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2216 b hb (by omega) (by omega)
          else
            if h_51742170 : b < 51742170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2217 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2218 b hb (by omega) (by omega)
      else
        if h_51742210 : b < 51742210 then
          if h_51742190 : b < 51742190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2219 b hb (by omega) (by omega)
          else
            if h_51742200 : b < 51742200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2220 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2221 b hb (by omega) (by omega)
        else
          if h_51742230 : b < 51742230 then
            if h_51742220 : b < 51742220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2222 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2223 b hb (by omega) (by omega)
          else
            if h_51742240 : b < 51742240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2224 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2225 b hb (by omega) (by omega)
  else
    if h_51742370 : b < 51742370 then
      if h_51742310 : b < 51742310 then
        if h_51742280 : b < 51742280 then
          if h_51742260 : b < 51742260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2226 b hb (by omega) (by omega)
          else
            if h_51742270 : b < 51742270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2227 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2228 b hb (by omega) (by omega)
        else
          if h_51742290 : b < 51742290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2229 b hb (by omega) (by omega)
          else
            if h_51742300 : b < 51742300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2230 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2231 b hb (by omega) (by omega)
      else
        if h_51742340 : b < 51742340 then
          if h_51742320 : b < 51742320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2232 b hb (by omega) (by omega)
          else
            if h_51742330 : b < 51742330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2233 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2234 b hb (by omega) (by omega)
        else
          if h_51742350 : b < 51742350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2235 b hb (by omega) (by omega)
          else
            if h_51742360 : b < 51742360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2236 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2237 b hb (by omega) (by omega)
    else
      if h_51742430 : b < 51742430 then
        if h_51742400 : b < 51742400 then
          if h_51742380 : b < 51742380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2238 b hb (by omega) (by omega)
          else
            if h_51742390 : b < 51742390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2239 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2240 b hb (by omega) (by omega)
        else
          if h_51742410 : b < 51742410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2241 b hb (by omega) (by omega)
          else
            if h_51742420 : b < 51742420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2242 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2243 b hb (by omega) (by omega)
      else
        if h_51742460 : b < 51742460 then
          if h_51742440 : b < 51742440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2244 b hb (by omega) (by omega)
          else
            if h_51742450 : b < 51742450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2245 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2246 b hb (by omega) (by omega)
        else
          if h_51742480 : b < 51742480 then
            if h_51742470 : b < 51742470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2247 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2248 b hb (by omega) (by omega)
          else
            if h_51742490 : b < 51742490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2249 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k2250 b hb (by omega) (by omega)
