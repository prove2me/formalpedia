-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-14T17:43:33.444289+00:00
-- url     : https://prove2.me/submissions/1b3a8d4f-a801-42ca-8ae8-411678d2a623

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_49.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3201
import Theorems.hex_20.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3202
import Theorems.hex_69.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3203
import Theorems.hex_0e.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3204
import Theorems.hex_c8.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3205
import Theorems.hex_83.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3206
import Theorems.hex_01.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3207
import Theorems.hex_71.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3208
import Theorems.hex_7d.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3209
import Theorems.hex_3d.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3210
import Theorems.hex_b3.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3211
import Theorems.hex_b2.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3212
import Theorems.hex_94.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3213
import Theorems.hex_83.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3214
import Theorems.hex_3d.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3215
import Theorems.hex_a2.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3216
import Theorems.hex_c1.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3217
import Theorems.hex_20.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3218
import Theorems.hex_75.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3219
import Theorems.hex_e9.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3220
import Theorems.hex_7b.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3221
import Theorems.hex_b5.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3222
import Theorems.hex_a4.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3223
import Theorems.hex_64.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3224
import Theorems.hex_14.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3225
import Theorems.hex_a7.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3226
import Theorems.hex_58.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3227
import Theorems.hex_dd.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3228
import Theorems.hex_c8.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3229
import Theorems.hex_f8.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3230
import Theorems.hex_58.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3231
import Theorems.hex_44.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3232
import Theorems.hex_4e.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3233
import Theorems.hex_b4.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3234
import Theorems.hex_6c.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3235
import Theorems.hex_4d.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3236
import Theorems.hex_20.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3237
import Theorems.hex_84.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3238
import Theorems.hex_9e.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3239
import Theorems.hex_3c.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3240
import Theorems.hex_c3.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3241
import Theorems.hex_e3.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3242
import Theorems.hex_71.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3243
import Theorems.hex_7c.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3244
import Theorems.hex_1a.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3245
import Theorems.hex_7e.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3246
import Theorems.hex_a2.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3247
import Theorems.hex_f4.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3248
import Theorems.hex_03.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3249
import Theorems.hex_f8.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3250

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65` (blocks [51632000, 51632500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51632000 <= b) (hhi : b < 51632500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51632250 with h24 | h24
  · rcases Nat.lt_or_ge b 51632130 with h12 | h12
    · rcases Nat.lt_or_ge b 51632070 with h6 | h6
      · rcases Nat.lt_or_ge b 51632040 with h3 | h3
        · rcases Nat.lt_or_ge b 51632020 with h1 | h1
          · rcases Nat.lt_or_ge b 51632010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3201 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3202 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51632030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3203 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3204 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51632060 with h5 | h5
          · rcases Nat.lt_or_ge b 51632050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3205 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3206 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3207 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51632100 with h9 | h9
        · rcases Nat.lt_or_ge b 51632090 with h8 | h8
          · rcases Nat.lt_or_ge b 51632080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3208 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3209 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3210 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51632120 with h11 | h11
          · rcases Nat.lt_or_ge b 51632110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3211 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3212 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3213 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51632190 with h18 | h18
      · rcases Nat.lt_or_ge b 51632160 with h15 | h15
        · rcases Nat.lt_or_ge b 51632150 with h14 | h14
          · rcases Nat.lt_or_ge b 51632140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3214 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3215 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3216 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51632180 with h17 | h17
          · rcases Nat.lt_or_ge b 51632170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3217 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3218 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3219 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51632220 with h21 | h21
        · rcases Nat.lt_or_ge b 51632210 with h20 | h20
          · rcases Nat.lt_or_ge b 51632200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3220 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3221 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3222 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51632240 with h23 | h23
          · rcases Nat.lt_or_ge b 51632230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3223 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3224 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3225 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51632380 with h37 | h37
    · rcases Nat.lt_or_ge b 51632320 with h31 | h31
      · rcases Nat.lt_or_ge b 51632290 with h28 | h28
        · rcases Nat.lt_or_ge b 51632270 with h26 | h26
          · rcases Nat.lt_or_ge b 51632260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3226 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3227 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51632280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3228 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3229 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51632310 with h30 | h30
          · rcases Nat.lt_or_ge b 51632300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3230 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3231 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3232 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51632350 with h34 | h34
        · rcases Nat.lt_or_ge b 51632340 with h33 | h33
          · rcases Nat.lt_or_ge b 51632330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3233 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3234 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3235 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51632370 with h36 | h36
          · rcases Nat.lt_or_ge b 51632360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3236 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3237 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3238 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51632440 with h43 | h43
      · rcases Nat.lt_or_ge b 51632410 with h40 | h40
        · rcases Nat.lt_or_ge b 51632400 with h39 | h39
          · rcases Nat.lt_or_ge b 51632390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3239 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3240 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3241 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51632430 with h42 | h42
          · rcases Nat.lt_or_ge b 51632420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3242 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3243 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3244 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51632470 with h46 | h46
        · rcases Nat.lt_or_ge b 51632460 with h45 | h45
          · rcases Nat.lt_or_ge b 51632450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3245 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3246 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3247 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51632490 with h48 | h48
          · rcases Nat.lt_or_ge b 51632480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3248 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3249 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k3250 b hb (by omega) (by omega)
