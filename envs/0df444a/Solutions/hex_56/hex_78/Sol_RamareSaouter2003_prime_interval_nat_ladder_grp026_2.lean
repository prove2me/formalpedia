-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp026
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:26.17358+00:00
-- url     : https://prove2.me/submissions/e5b0a84d-d89a-45f9-a128-47b7ffffee3e

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_e3.hex_1c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01251
import Theorems.hex_36.hex_f5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01252
import Theorems.hex_64.hex_50.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01253
import Theorems.hex_ce.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01254
import Theorems.hex_1a.hex_a9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01255
import Theorems.hex_6d.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01256
import Theorems.hex_5b.hex_83.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01257
import Theorems.hex_2b.hex_3c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01258
import Theorems.hex_ee.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01259
import Theorems.hex_c3.hex_52.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01260
import Theorems.hex_5a.hex_6b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01261
import Theorems.hex_12.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01262
import Theorems.hex_a1.hex_97.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01263
import Theorems.hex_4c.hex_43.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01264
import Theorems.hex_43.hex_8d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01265
import Theorems.hex_56.hex_8d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01266
import Theorems.hex_27.hex_8a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01267
import Theorems.hex_e2.hex_e9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01268
import Theorems.hex_ea.hex_b1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01269
import Theorems.hex_d3.hex_cd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01270
import Theorems.hex_cd.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01271
import Theorems.hex_50.hex_c5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01272
import Theorems.hex_9a.hex_3e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01273
import Theorems.hex_0c.hex_df.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01274
import Theorems.hex_a3.hex_69.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01275
import Theorems.hex_65.hex_97.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01276
import Theorems.hex_27.hex_1a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01277
import Theorems.hex_22.hex_2e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01278
import Theorems.hex_9c.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01279
import Theorems.hex_cc.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01280
import Theorems.hex_d0.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01281
import Theorems.hex_77.hex_b7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01282
import Theorems.hex_67.hex_c8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01283
import Theorems.hex_41.hex_a3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01284
import Theorems.hex_ae.hex_00.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01285
import Theorems.hex_be.hex_7b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01286
import Theorems.hex_00.hex_30.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01287
import Theorems.hex_78.hex_5e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01288
import Theorems.hex_b5.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01289
import Theorems.hex_c6.hex_52.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01290
import Theorems.hex_e9.hex_e7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01291
import Theorems.hex_b1.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01292
import Theorems.hex_7d.hex_c5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01293
import Theorems.hex_a9.hex_cb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01294
import Theorems.hex_f4.hex_eb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01295
import Theorems.hex_11.hex_4a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01296
import Theorems.hex_a6.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01297
import Theorems.hex_bd.hex_bb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01298
import Theorems.hex_89.hex_e5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01299
import Theorems.hex_f2.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01300

theorem solution (n : Nat)
    (hn : 189054413519 < n) (hupper : n <= 214261267621) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_201259941457 : n ≤ 201259941457 then
    if h_194816931391 : n ≤ 194816931391 then
      if h_191913844049 : n ≤ 191913844049 then
        if h_190478713319 : n ≤ 190478713319 then
          if h_189527981827 : n ≤ 189527981827 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01251 n (by omega) (by omega)
          else
            if h_190002747371 : n ≤ 190002747371 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01252 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01253 n (by omega) (by omega)
        else
          if h_190955882707 : n ≤ 190955882707 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01254 n (by omega) (by omega)
          else
            if h_191434258549 : n ≤ 191434258549 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01255 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01256 n (by omega) (by omega)
      else
        if h_193359888811 : n ≤ 193359888811 then
          if h_192394642093 : n ≤ 192394642093 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01257 n (by omega) (by omega)
          else
            if h_192876656023 : n ≤ 192876656023 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01258 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01259 n (by omega) (by omega)
        else
          if h_193844343461 : n ≤ 193844343461 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01260 n (by omega) (by omega)
          else
            if h_194330023319 : n ≤ 194330023319 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01261 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01262 n (by omega) (by omega)
    else
      if h_197764348493 : n ≤ 197764348493 then
        if h_196285056307 : n ≤ 196285056307 then
          if h_195305070823 : n ≤ 195305070823 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01263 n (by omega) (by omega)
          else
            if h_195794444737 : n ≤ 195794444737 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01264 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01265 n (by omega) (by omega)
        else
          if h_196776908689 : n ≤ 196776908689 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01266 n (by omega) (by omega)
          else
            if h_197270005027 : n ≤ 197270005027 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01267 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01268 n (by omega) (by omega)
      else
        if h_199254893707 : n ≤ 199254893707 then
          if h_198259942301 : n ≤ 198259942301 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01269 n (by omega) (by omega)
          else
            if h_198756789643 : n ≤ 198756789643 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01270 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01271 n (by omega) (by omega)
        else
          if h_200254884847 : n ≤ 200254884847 then
            if h_199754257711 : n ≤ 199754257711 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01272 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01273 n (by omega) (by omega)
          else
            if h_200756778367 : n ≤ 200756778367 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01274 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01275 n (by omega) (by omega)
  else
    if h_207398115667 : n ≤ 207398115667 then
      if h_204305763691 : n ≤ 204305763691 then
        if h_202777080739 : n ≤ 202777080739 then
          if h_201764377357 : n ≤ 201764377357 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01276 n (by omega) (by omega)
          else
            if h_202270089391 : n ≤ 202270089391 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01277 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01278 n (by omega) (by omega)
        else
          if h_203285354761 : n ≤ 203285354761 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01279 n (by omega) (by omega)
          else
            if h_203794914667 : n ≤ 203794914667 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01280 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01281 n (by omega) (by omega)
      else
        if h_205846078897 : n ≤ 205846078897 then
          if h_204817905209 : n ≤ 204817905209 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01282 n (by omega) (by omega)
          else
            if h_205331342519 : n ≤ 205331342519 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01283 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01284 n (by omega) (by omega)
        else
          if h_206362117651 : n ≤ 206362117651 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01285 n (by omega) (by omega)
          else
            if h_206879462137 : n ≤ 206879462137 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01286 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01287 n (by omega) (by omega)
    else
      if h_210537714581 : n ≤ 210537714581 then
        if h_208961963983 : n ≤ 208961963983 then
          if h_207918081577 : n ≤ 207918081577 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01288 n (by omega) (by omega)
          else
            if h_208439363203 : n ≤ 208439363203 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01289 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01290 n (by omega) (by omega)
        else
          if h_209485887241 : n ≤ 209485887241 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01291 n (by omega) (by omega)
          else
            if h_210011136289 : n ≤ 210011136289 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01292 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01293 n (by omega) (by omega)
      else
        if h_212125458893 : n ≤ 212125458893 then
          if h_211065625549 : n ≤ 211065625549 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01294 n (by omega) (by omega)
          else
            if h_211594872539 : n ≤ 211594872539 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01295 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01296 n (by omega) (by omega)
        else
          if h_213190663793 : n ≤ 213190663793 then
            if h_212657388199 : n ≤ 212657388199 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01297 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01298 n (by omega) (by omega)
          else
            if h_213725289103 : n ≤ 213725289103 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01299 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01300 n (by omega) (by omega)
