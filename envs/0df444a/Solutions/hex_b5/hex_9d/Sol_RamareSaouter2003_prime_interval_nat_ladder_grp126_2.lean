-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp126
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:33.681704+00:00
-- url     : https://prove2.me/submissions/f9b54114-23cd-4773-b508-639119f033d6

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_b5.hex_94.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06251
import Theorems.hex_c2.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06252
import Theorems.hex_76.hex_bc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06253
import Theorems.hex_9e.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06254
import Theorems.hex_a9.hex_9f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06255
import Theorems.hex_96.hex_88.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06256
import Theorems.hex_86.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06257
import Theorems.hex_78.hex_24.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06258
import Theorems.hex_0c.hex_08.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06259
import Theorems.hex_f7.hex_54.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06260
import Theorems.hex_28.hex_49.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06261
import Theorems.hex_6c.hex_4b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06262
import Theorems.hex_39.hex_f9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06263
import Theorems.hex_08.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06264
import Theorems.hex_2f.hex_50.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06265
import Theorems.hex_95.hex_07.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06266
import Theorems.hex_cf.hex_ce.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06267
import Theorems.hex_70.hex_5c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06268
import Theorems.hex_df.hex_4c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06269
import Theorems.hex_3f.hex_56.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06270
import Theorems.hex_23.hex_32.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06271
import Theorems.hex_62.hex_11.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06272
import Theorems.hex_23.hex_f7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06273
import Theorems.hex_35.hex_1f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06274
import Theorems.hex_50.hex_63.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06275
import Theorems.hex_73.hex_0b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06276
import Theorems.hex_b4.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06277
import Theorems.hex_46.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06278
import Theorems.hex_4b.hex_a3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06279
import Theorems.hex_14.hex_56.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06280
import Theorems.hex_87.hex_51.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06281
import Theorems.hex_0b.hex_5b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06282
import Theorems.hex_3e.hex_25.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06283
import Theorems.hex_be.hex_e2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06284
import Theorems.hex_8e.hex_60.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06285
import Theorems.hex_93.hex_9e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06286
import Theorems.hex_d8.hex_f8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06287
import Theorems.hex_c9.hex_f9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06288
import Theorems.hex_b8.hex_fd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06289
import Theorems.hex_46.hex_8c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06290
import Theorems.hex_7a.hex_8b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06291
import Theorems.hex_91.hex_af.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06292
import Theorems.hex_aa.hex_9a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06293
import Theorems.hex_2a.hex_85.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06294
import Theorems.hex_12.hex_04.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06295
import Theorems.hex_39.hex_62.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06296
import Theorems.hex_e7.hex_cb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06297
import Theorems.hex_32.hex_82.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06298
import Theorems.hex_90.hex_52.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06299
import Theorems.hex_d1.hex_45.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06300

theorem solution (n : Nat)
    (hn : 106600483443424039 < n) (hupper : n <= 122786617740997081) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_114407647347655577 : n ≤ 114407647347655577 then
    if h_110279076384119267 : n ≤ 110279076384119267 then
      if h_108424167478593523 : n ≤ 108424167478593523 then
        if h_107508432567857033 : n ≤ 107508432567857033 then
          if h_106902290121949957 : n ≤ 106902290121949957 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06251 n (by omega) (by omega)
          else
            if h_107204941204112207 : n ≤ 107204941204112207 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06252 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06253 n (by omega) (by omega)
        else
          if h_107812811317426807 : n ≤ 107812811317426807 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06254 n (by omega) (by omega)
          else
            if h_108118055668323637 : n ≤ 108118055668323637 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06255 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06256 n (by omega) (by omega)
      else
        if h_109347685849068497 : n ≤ 109347685849068497 then
          if h_108731134091671409 : n ≤ 108731134091671409 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06257 n (by omega) (by omega)
          else
            if h_109038979759094299 : n ≤ 109038979759094299 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06258 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06259 n (by omega) (by omega)
        else
          if h_109657264735810201 : n ≤ 109657264735810201 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06260 n (by omega) (by omega)
          else
            if h_109967736284317837 : n ≤ 109967736284317837 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06261 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06262 n (by omega) (by omega)
    else
      if h_112165717262920351 : n ≤ 112165717262920351 then
        if h_111218377315004009 : n ≤ 111218377315004009 then
          if h_110591290241046059 : n ≤ 110591290241046059 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06263 n (by omega) (by omega)
          else
            if h_110904407719328141 : n ≤ 110904407719328141 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06264 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06265 n (by omega) (by omega)
        else
          if h_111533265637107733 : n ≤ 111533265637107733 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06266 n (by omega) (by omega)
          else
            if h_111849045882146059 : n ≤ 111849045882146059 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06267 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06268 n (by omega) (by omega)
      else
        if h_113121108106723967 : n ≤ 113121108106723967 then
          if h_112483289134879583 : n ≤ 112483289134879583 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06269 n (by omega) (by omega)
          else
            if h_112801749186413951 : n ≤ 112801749186413951 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06270 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06271 n (by omega) (by omega)
        else
          if h_113762567167662821 : n ≤ 113762567167662821 then
            if h_113441385935546219 : n ≤ 113441385935546219 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06272 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06273 n (by omega) (by omega)
          else
            if h_114084659726767511 : n ≤ 114084659726767511 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06274 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06275 n (by omega) (by omega)
  else
    if h_118355679338672641 : n ≤ 118355679338672641 then
      if h_116364914023190941 : n ≤ 116364914023190941 then
        if h_115382109778946809 : n ≤ 115382109778946809 then
          if h_114731529133929163 : n ≤ 114731529133929163 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06276 n (by omega) (by omega)
          else
            if h_115056363274498049 : n ≤ 115056363274498049 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06277 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06278 n (by omega) (by omega)
        else
          if h_115708783406383901 : n ≤ 115708783406383901 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06279 n (by omega) (by omega)
          else
            if h_116036380081537403 : n ≤ 116036380081537403 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06280 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06281 n (by omega) (by omega)
      else
        if h_117356082677450921 : n ≤ 117356082677450921 then
          if h_116694372163098047 : n ≤ 116694372163098047 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06282 n (by omega) (by omega)
          else
            if h_117024755130583151 : n ≤ 117024755130583151 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06283 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06284 n (by omega) (by omega)
        else
          if h_117688351323514513 : n ≤ 117688351323514513 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06285 n (by omega) (by omega)
          else
            if h_118021558269765713 : n ≤ 118021558269765713 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06286 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06287 n (by omega) (by omega)
    else
      if h_120380515172761223 : n ≤ 120380515172761223 then
        if h_119363811589688051 : n ≤ 119363811589688051 then
          if h_118690779840681359 : n ≤ 118690779840681359 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06288 n (by omega) (by omega)
          else
            if h_119026812869483219 : n ≤ 119026812869483219 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06289 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06290 n (by omega) (by omega)
        else
          if h_119701745408197361 : n ≤ 119701745408197361 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06291 n (by omega) (by omega)
          else
            if h_120040657244675471 : n ≤ 120040657244675471 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06292 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06293 n (by omega) (by omega)
      else
        if h_121405902510004141 : n ≤ 121405902510004141 then
          if h_120721339948680379 : n ≤ 120721339948680379 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06294 n (by omega) (by omega)
          else
            if h_121063137830700271 : n ≤ 121063137830700271 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06295 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06296 n (by omega) (by omega)
        else
          if h_122094318125156627 : n ≤ 122094318125156627 then
            if h_121749622770292619 : n ≤ 121749622770292619 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06297 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06298 n (by omega) (by omega)
          else
            if h_122440003202026733 : n ≤ 122440003202026733 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06299 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06300 n (by omega) (by omega)
