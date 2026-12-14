-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_s05
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-14T17:33:34.031106+00:00
-- url     : https://prove2.me/submissions/ee81b3b3-6d9c-4088-9f35-28665eefa111

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_2b.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0201
import Theorems.hex_af.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0202
import Theorems.hex_aa.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0203
import Theorems.hex_99.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0204
import Theorems.hex_3d.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0205
import Theorems.hex_19.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0206
import Theorems.hex_d2.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0207
import Theorems.hex_8a.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0208
import Theorems.hex_14.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0209
import Theorems.hex_9a.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0210
import Theorems.hex_86.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0211
import Theorems.hex_fd.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0212
import Theorems.hex_7d.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0213
import Theorems.hex_5c.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0214
import Theorems.hex_df.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0215
import Theorems.hex_e8.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0216
import Theorems.hex_08.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0217
import Theorems.hex_40.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0218
import Theorems.hex_06.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0219
import Theorems.hex_a9.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0220
import Theorems.hex_51.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0221
import Theorems.hex_f3.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0222
import Theorems.hex_bd.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0223
import Theorems.hex_65.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0224
import Theorems.hex_b2.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0225
import Theorems.hex_5f.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0226
import Theorems.hex_fa.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0227
import Theorems.hex_a1.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0228
import Theorems.hex_55.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0229
import Theorems.hex_e8.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0230
import Theorems.hex_4c.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0231
import Theorems.hex_cc.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0232
import Theorems.hex_59.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0233
import Theorems.hex_b9.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0234
import Theorems.hex_03.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0235
import Theorems.hex_0d.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0236
import Theorems.hex_62.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0237
import Theorems.hex_7f.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0238
import Theorems.hex_bf.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0239
import Theorems.hex_e5.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0240
import Theorems.hex_83.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0241
import Theorems.hex_f3.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0242
import Theorems.hex_f3.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0243
import Theorems.hex_ad.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0244
import Theorems.hex_5c.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0245
import Theorems.hex_39.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0246
import Theorems.hex_be.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0247
import Theorems.hex_8f.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0248
import Theorems.hex_3d.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0249
import Theorems.hex_fe.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0250

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_s05` (blocks [51882000, 51882500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51882000 <= b) (hhi : b < 51882500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51882250 with h24 | h24
  · rcases Nat.lt_or_ge b 51882130 with h12 | h12
    · rcases Nat.lt_or_ge b 51882070 with h6 | h6
      · rcases Nat.lt_or_ge b 51882040 with h3 | h3
        · rcases Nat.lt_or_ge b 51882020 with h1 | h1
          · rcases Nat.lt_or_ge b 51882010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0201 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0202 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51882030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0203 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0204 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51882060 with h5 | h5
          · rcases Nat.lt_or_ge b 51882050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0205 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0206 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0207 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51882100 with h9 | h9
        · rcases Nat.lt_or_ge b 51882090 with h8 | h8
          · rcases Nat.lt_or_ge b 51882080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0208 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0209 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0210 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51882120 with h11 | h11
          · rcases Nat.lt_or_ge b 51882110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0211 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0212 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0213 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51882190 with h18 | h18
      · rcases Nat.lt_or_ge b 51882160 with h15 | h15
        · rcases Nat.lt_or_ge b 51882150 with h14 | h14
          · rcases Nat.lt_or_ge b 51882140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0214 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0215 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0216 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51882180 with h17 | h17
          · rcases Nat.lt_or_ge b 51882170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0217 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0218 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0219 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51882220 with h21 | h21
        · rcases Nat.lt_or_ge b 51882210 with h20 | h20
          · rcases Nat.lt_or_ge b 51882200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0220 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0221 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0222 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51882240 with h23 | h23
          · rcases Nat.lt_or_ge b 51882230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0223 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0224 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0225 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51882380 with h37 | h37
    · rcases Nat.lt_or_ge b 51882320 with h31 | h31
      · rcases Nat.lt_or_ge b 51882290 with h28 | h28
        · rcases Nat.lt_or_ge b 51882270 with h26 | h26
          · rcases Nat.lt_or_ge b 51882260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0226 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0227 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51882280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0228 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0229 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51882310 with h30 | h30
          · rcases Nat.lt_or_ge b 51882300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0230 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0231 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0232 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51882350 with h34 | h34
        · rcases Nat.lt_or_ge b 51882340 with h33 | h33
          · rcases Nat.lt_or_ge b 51882330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0233 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0234 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0235 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51882370 with h36 | h36
          · rcases Nat.lt_or_ge b 51882360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0236 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0237 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0238 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51882440 with h43 | h43
      · rcases Nat.lt_or_ge b 51882410 with h40 | h40
        · rcases Nat.lt_or_ge b 51882400 with h39 | h39
          · rcases Nat.lt_or_ge b 51882390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0239 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0240 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0241 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51882430 with h42 | h42
          · rcases Nat.lt_or_ge b 51882420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0242 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0243 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0244 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51882470 with h46 | h46
        · rcases Nat.lt_or_ge b 51882460 with h45 | h45
          · rcases Nat.lt_or_ge b 51882450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0245 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0246 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0247 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51882490 with h48 | h48
          · rcases Nat.lt_or_ge b 51882480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0248 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0249 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k0250 b hb (by omega) (by omega)
