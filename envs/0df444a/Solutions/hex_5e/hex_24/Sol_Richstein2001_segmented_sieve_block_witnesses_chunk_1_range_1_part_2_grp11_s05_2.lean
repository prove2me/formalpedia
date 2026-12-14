-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s05
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:19:50.453799+00:00
-- url     : https://prove2.me/submissions/7f062ede-ff2f-4c58-b083-21a41882ce58

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_bb.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0201
import Theorems.hex_3d.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0202
import Theorems.hex_a2.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0203
import Theorems.hex_4a.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0204
import Theorems.hex_93.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0205
import Theorems.hex_c4.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0206
import Theorems.hex_49.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0207
import Theorems.hex_a6.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0208
import Theorems.hex_fa.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0209
import Theorems.hex_3c.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0210
import Theorems.hex_01.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0211
import Theorems.hex_4d.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0212
import Theorems.hex_c3.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0213
import Theorems.hex_77.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0214
import Theorems.hex_71.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0215
import Theorems.hex_c0.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0216
import Theorems.hex_54.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0217
import Theorems.hex_81.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0218
import Theorems.hex_9f.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0219
import Theorems.hex_27.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0220
import Theorems.hex_68.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0221
import Theorems.hex_bf.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0222
import Theorems.hex_72.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0223
import Theorems.hex_7e.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0224
import Theorems.hex_7f.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0225
import Theorems.hex_52.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0226
import Theorems.hex_b9.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0227
import Theorems.hex_85.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0228
import Theorems.hex_aa.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0229
import Theorems.hex_14.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0230
import Theorems.hex_1a.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0231
import Theorems.hex_ce.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0232
import Theorems.hex_37.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0233
import Theorems.hex_13.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0234
import Theorems.hex_01.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0235
import Theorems.hex_35.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0236
import Theorems.hex_fc.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0237
import Theorems.hex_12.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0238
import Theorems.hex_96.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0239
import Theorems.hex_fa.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0240
import Theorems.hex_d2.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0241
import Theorems.hex_80.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0242
import Theorems.hex_5b.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0243
import Theorems.hex_ac.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0244
import Theorems.hex_b1.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0245
import Theorems.hex_59.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0246
import Theorems.hex_de.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0247
import Theorems.hex_7a.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0248
import Theorems.hex_fc.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0249
import Theorems.hex_3b.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0250

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51402000 <= b) (hhi : b < 51402500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51402250 : b < 51402250 then
    if h_51402120 : b < 51402120 then
      if h_51402060 : b < 51402060 then
        if h_51402030 : b < 51402030 then
          if h_51402010 : b < 51402010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0201 b hb (by omega) (by omega)
          else
            if h_51402020 : b < 51402020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0202 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0203 b hb (by omega) (by omega)
        else
          if h_51402040 : b < 51402040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0204 b hb (by omega) (by omega)
          else
            if h_51402050 : b < 51402050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0205 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0206 b hb (by omega) (by omega)
      else
        if h_51402090 : b < 51402090 then
          if h_51402070 : b < 51402070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0207 b hb (by omega) (by omega)
          else
            if h_51402080 : b < 51402080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0208 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0209 b hb (by omega) (by omega)
        else
          if h_51402100 : b < 51402100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0210 b hb (by omega) (by omega)
          else
            if h_51402110 : b < 51402110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0211 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0212 b hb (by omega) (by omega)
    else
      if h_51402180 : b < 51402180 then
        if h_51402150 : b < 51402150 then
          if h_51402130 : b < 51402130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0213 b hb (by omega) (by omega)
          else
            if h_51402140 : b < 51402140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0214 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0215 b hb (by omega) (by omega)
        else
          if h_51402160 : b < 51402160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0216 b hb (by omega) (by omega)
          else
            if h_51402170 : b < 51402170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0217 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0218 b hb (by omega) (by omega)
      else
        if h_51402210 : b < 51402210 then
          if h_51402190 : b < 51402190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0219 b hb (by omega) (by omega)
          else
            if h_51402200 : b < 51402200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0220 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0221 b hb (by omega) (by omega)
        else
          if h_51402230 : b < 51402230 then
            if h_51402220 : b < 51402220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0222 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0223 b hb (by omega) (by omega)
          else
            if h_51402240 : b < 51402240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0224 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0225 b hb (by omega) (by omega)
  else
    if h_51402370 : b < 51402370 then
      if h_51402310 : b < 51402310 then
        if h_51402280 : b < 51402280 then
          if h_51402260 : b < 51402260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0226 b hb (by omega) (by omega)
          else
            if h_51402270 : b < 51402270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0227 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0228 b hb (by omega) (by omega)
        else
          if h_51402290 : b < 51402290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0229 b hb (by omega) (by omega)
          else
            if h_51402300 : b < 51402300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0230 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0231 b hb (by omega) (by omega)
      else
        if h_51402340 : b < 51402340 then
          if h_51402320 : b < 51402320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0232 b hb (by omega) (by omega)
          else
            if h_51402330 : b < 51402330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0233 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0234 b hb (by omega) (by omega)
        else
          if h_51402350 : b < 51402350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0235 b hb (by omega) (by omega)
          else
            if h_51402360 : b < 51402360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0236 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0237 b hb (by omega) (by omega)
    else
      if h_51402430 : b < 51402430 then
        if h_51402400 : b < 51402400 then
          if h_51402380 : b < 51402380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0238 b hb (by omega) (by omega)
          else
            if h_51402390 : b < 51402390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0239 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0240 b hb (by omega) (by omega)
        else
          if h_51402410 : b < 51402410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0241 b hb (by omega) (by omega)
          else
            if h_51402420 : b < 51402420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0242 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0243 b hb (by omega) (by omega)
      else
        if h_51402460 : b < 51402460 then
          if h_51402440 : b < 51402440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0244 b hb (by omega) (by omega)
          else
            if h_51402450 : b < 51402450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0245 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0246 b hb (by omega) (by omega)
        else
          if h_51402480 : b < 51402480 then
            if h_51402470 : b < 51402470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0247 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0248 b hb (by omega) (by omega)
          else
            if h_51402490 : b < 51402490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0249 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k0250 b hb (by omega) (by omega)
