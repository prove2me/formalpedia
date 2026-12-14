-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_s65
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-14T00:24:39.454698+00:00
-- url     : https://prove2.me/submissions/9a35aade-d466-42ee-a09c-05f7c1077af5

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_04.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3201
import Theorems.hex_8a.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3202
import Theorems.hex_fe.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3203
import Theorems.hex_e5.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3204
import Theorems.hex_ad.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3205
import Theorems.hex_4f.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3206
import Theorems.hex_a2.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3207
import Theorems.hex_35.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3208
import Theorems.hex_f5.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3209
import Theorems.hex_f9.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3210
import Theorems.hex_47.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3211
import Theorems.hex_51.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3212
import Theorems.hex_39.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3213
import Theorems.hex_4b.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3214
import Theorems.hex_02.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3215
import Theorems.hex_96.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3216
import Theorems.hex_8f.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3217
import Theorems.hex_bb.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3218
import Theorems.hex_3f.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3219
import Theorems.hex_2c.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3220
import Theorems.hex_34.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3221
import Theorems.hex_5a.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3222
import Theorems.hex_a9.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3223
import Theorems.hex_93.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3224
import Theorems.hex_98.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3225
import Theorems.hex_9c.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3226
import Theorems.hex_50.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3227
import Theorems.hex_f1.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3228
import Theorems.hex_86.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3229
import Theorems.hex_0c.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3230
import Theorems.hex_07.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3231
import Theorems.hex_d1.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3232
import Theorems.hex_26.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3233
import Theorems.hex_1d.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3234
import Theorems.hex_50.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3235
import Theorems.hex_69.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3236
import Theorems.hex_50.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3237
import Theorems.hex_a0.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3238
import Theorems.hex_33.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3239
import Theorems.hex_ea.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3240
import Theorems.hex_66.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3241
import Theorems.hex_96.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3242
import Theorems.hex_41.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3243
import Theorems.hex_ef.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3244
import Theorems.hex_8e.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3245
import Theorems.hex_a0.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3246
import Theorems.hex_f7.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3247
import Theorems.hex_33.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3248
import Theorems.hex_f9.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3249
import Theorems.hex_a4.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3250

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_s65` (blocks [51712000, 51712500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51712000 <= b) (hhi : b < 51712500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51712250 with h24 | h24
  · rcases Nat.lt_or_ge b 51712130 with h12 | h12
    · rcases Nat.lt_or_ge b 51712070 with h6 | h6
      · rcases Nat.lt_or_ge b 51712040 with h3 | h3
        · rcases Nat.lt_or_ge b 51712020 with h1 | h1
          · rcases Nat.lt_or_ge b 51712010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3201 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3202 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51712030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3203 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3204 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51712060 with h5 | h5
          · rcases Nat.lt_or_ge b 51712050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3205 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3206 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3207 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51712100 with h9 | h9
        · rcases Nat.lt_or_ge b 51712090 with h8 | h8
          · rcases Nat.lt_or_ge b 51712080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3208 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3209 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3210 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51712120 with h11 | h11
          · rcases Nat.lt_or_ge b 51712110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3211 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3212 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3213 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51712190 with h18 | h18
      · rcases Nat.lt_or_ge b 51712160 with h15 | h15
        · rcases Nat.lt_or_ge b 51712150 with h14 | h14
          · rcases Nat.lt_or_ge b 51712140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3214 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3215 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3216 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51712180 with h17 | h17
          · rcases Nat.lt_or_ge b 51712170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3217 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3218 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3219 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51712220 with h21 | h21
        · rcases Nat.lt_or_ge b 51712210 with h20 | h20
          · rcases Nat.lt_or_ge b 51712200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3220 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3221 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3222 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51712240 with h23 | h23
          · rcases Nat.lt_or_ge b 51712230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3223 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3224 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3225 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51712380 with h37 | h37
    · rcases Nat.lt_or_ge b 51712320 with h31 | h31
      · rcases Nat.lt_or_ge b 51712290 with h28 | h28
        · rcases Nat.lt_or_ge b 51712270 with h26 | h26
          · rcases Nat.lt_or_ge b 51712260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3226 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3227 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51712280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3228 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3229 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51712310 with h30 | h30
          · rcases Nat.lt_or_ge b 51712300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3230 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3231 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3232 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51712350 with h34 | h34
        · rcases Nat.lt_or_ge b 51712340 with h33 | h33
          · rcases Nat.lt_or_ge b 51712330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3233 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3234 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3235 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51712370 with h36 | h36
          · rcases Nat.lt_or_ge b 51712360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3236 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3237 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3238 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51712440 with h43 | h43
      · rcases Nat.lt_or_ge b 51712410 with h40 | h40
        · rcases Nat.lt_or_ge b 51712400 with h39 | h39
          · rcases Nat.lt_or_ge b 51712390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3239 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3240 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3241 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51712430 with h42 | h42
          · rcases Nat.lt_or_ge b 51712420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3242 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3243 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3244 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51712470 with h46 | h46
        · rcases Nat.lt_or_ge b 51712460 with h45 | h45
          · rcases Nat.lt_or_ge b 51712450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3245 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3246 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3247 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51712490 with h48 | h48
          · rcases Nat.lt_or_ge b 51712480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3248 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3249 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k3250 b hb (by omega) (by omega)
