-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp086
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:12:55.522173+00:00
-- url     : https://prove2.me/submissions/9017ed92-9e59-4ebc-9e54-f386faea9722

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_a5.hex_8c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04251
import Theorems.hex_83.hex_9d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04252
import Theorems.hex_50.hex_62.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04253
import Theorems.hex_e4.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04254
import Theorems.hex_68.hex_c7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04255
import Theorems.hex_86.hex_3e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04256
import Theorems.hex_94.hex_ff.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04257
import Theorems.hex_17.hex_07.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04258
import Theorems.hex_d5.hex_4d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04259
import Theorems.hex_b2.hex_6c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04260
import Theorems.hex_15.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04261
import Theorems.hex_0f.hex_82.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04262
import Theorems.hex_d2.hex_42.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04263
import Theorems.hex_6e.hex_89.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04264
import Theorems.hex_9f.hex_7e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04265
import Theorems.hex_b9.hex_15.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04266
import Theorems.hex_e3.hex_69.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04267
import Theorems.hex_8e.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04268
import Theorems.hex_e3.hex_e1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04269
import Theorems.hex_c8.hex_5b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04270
import Theorems.hex_06.hex_a0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04271
import Theorems.hex_73.hex_ed.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04272
import Theorems.hex_21.hex_26.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04273
import Theorems.hex_f9.hex_d0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04274
import Theorems.hex_23.hex_9a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04275
import Theorems.hex_bc.hex_fc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04276
import Theorems.hex_b5.hex_aa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04277
import Theorems.hex_d3.hex_4b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04278
import Theorems.hex_3f.hex_83.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04279
import Theorems.hex_31.hex_51.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04280
import Theorems.hex_7a.hex_50.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04281
import Theorems.hex_2f.hex_60.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04282
import Theorems.hex_ad.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04283
import Theorems.hex_34.hex_fc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04284
import Theorems.hex_96.hex_8c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04285
import Theorems.hex_02.hex_28.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04286
import Theorems.hex_a5.hex_01.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04287
import Theorems.hex_60.hex_73.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04288
import Theorems.hex_cd.hex_04.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04289
import Theorems.hex_b8.hex_60.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04290
import Theorems.hex_e2.hex_69.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04291
import Theorems.hex_3a.hex_c7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04292
import Theorems.hex_cd.hex_cb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04293
import Theorems.hex_8c.hex_f1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04294
import Theorems.hex_e9.hex_4d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04295
import Theorems.hex_75.hex_64.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04296
import Theorems.hex_bd.hex_11.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04297
import Theorems.hex_95.hex_75.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04298
import Theorems.hex_fd.hex_a3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04299
import Theorems.hex_8f.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04300

theorem solution (n : Nat)
    (hn : 373647047298709 < n) (hupper : n <= 430355186223233) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_401000664624257 : n ≤ 401000664624257 then
    if h_386534317580057 : n ≤ 386534317580057 then
      if h_380036312430757 : n ≤ 380036312430757 then
        if h_376827221340389 : n ≤ 376827221340389 then
          if h_374703749487283 : n ≤ 374703749487283 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04251 n (by omega) (by omega)
          else
            if h_375763649628197 : n ≤ 375763649628197 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04252 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04253 n (by omega) (by omega)
        else
          if h_377893695866339 : n ≤ 377893695866339 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04254 n (by omega) (by omega)
          else
            if h_378963390489989 : n ≤ 378963390489989 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04255 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04256 n (by omega) (by omega)
      else
        if h_383270519880047 : n ≤ 383270519880047 then
          if h_381111843939163 : n ≤ 381111843939163 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04257 n (by omega) (by omega)
          else
            if h_382189401558347 : n ≤ 382189401558347 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04258 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04259 n (by omega) (by omega)
        else
          if h_384355359600089 : n ≤ 384355359600089 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04260 n (by omega) (by omega)
          else
            if h_385443460530643 : n ≤ 385443460530643 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04261 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04262 n (by omega) (by omega)
    else
      if h_393144231201077 : n ≤ 393144231201077 then
        if h_389824667806009 : n ≤ 389824667806009 then
          if h_387628488877459 : n ≤ 387628488877459 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04263 n (by omega) (by omega)
          else
            if h_388725545350463 : n ≤ 388725545350463 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04264 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04265 n (by omega) (by omega)
        else
          if h_390927871838297 : n ≤ 390927871838297 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04266 n (by omega) (by omega)
          else
            if h_392034337942259 : n ≤ 392034337942259 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04267 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04268 n (by omega) (by omega)
      else
        if h_396492283859267 : n ≤ 396492283859267 then
          if h_394256844580259 : n ≤ 394256844580259 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04269 n (by omega) (by omega)
          else
            if h_395373018820267 : n ≤ 395373018820267 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04270 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04271 n (by omega) (by omega)
        else
          if h_398740353090683 : n ≤ 398740353090683 then
            if h_397614805509617 : n ≤ 397614805509617 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04272 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04273 n (by omega) (by omega)
          else
            if h_399868930612321 : n ≤ 399868930612321 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04274 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04275 n (by omega) (by omega)
  else
    if h_414831712955981 : n ≤ 414831712955981 then
      if h_407857936167181 : n ≤ 407857936167181 then
        if h_404414713137247 : n ≤ 404414713137247 then
          if h_402135401596417 : n ≤ 402135401596417 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04276 n (by omega) (by omega)
          else
            if h_403273951385189 : n ≤ 403273951385189 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04277 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04278 n (by omega) (by omega)
        else
          if h_405558576261907 : n ≤ 405558576261907 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04279 n (by omega) (by omega)
          else
            if h_406706799180959 : n ≤ 406706799180959 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04280 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04281 n (by omega) (by omega)
      else
        if h_411329261576213 : n ≤ 411329261576213 then
          if h_409011023191163 : n ≤ 409011023191163 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04282 n (by omega) (by omega)
          else
            if h_410168370719201 : n ≤ 410168370719201 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04283 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04284 n (by omega) (by omega)
        else
          if h_412493539196929 : n ≤ 412493539196929 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04285 n (by omega) (by omega)
          else
            if h_413661047948641 : n ≤ 413661047948641 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04286 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04287 n (by omega) (by omega)
    else
      if h_421926268588907 : n ≤ 421926268588907 then
        if h_418363413355271 : n ≤ 418363413355271 then
          if h_416005337225701 : n ≤ 416005337225701 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04288 n (by omega) (by omega)
          else
            if h_417183073588507 : n ≤ 417183073588507 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04289 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04290 n (by omega) (by omega)
        else
          if h_419547796669387 : n ≤ 419547796669387 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04291 n (by omega) (by omega)
          else
            if h_420735248784451 : n ≤ 420735248784451 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04292 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04293 n (by omega) (by omega)
      else
        if h_425518464382153 : n ≤ 425518464382153 then
          if h_423119876692829 : n ≤ 423119876692829 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c04294 n (by omega) (by omega)
          else
            if h_424317808854553 : n ≤ 424317808854553 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04295 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04296 n (by omega) (by omega)
        else
          if h_427929912764929 : n ≤ 427929912764929 then
            if h_426722510783939 : n ≤ 426722510783939 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04297 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04298 n (by omega) (by omega)
          else
            if h_429140677581271 : n ≤ 429140677581271 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c04299 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c04300 n (by omega) (by omega)
