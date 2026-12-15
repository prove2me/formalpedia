-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp066
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:13:34.367723+00:00
-- url     : https://prove2.me/submissions/ab422d50-30eb-42f9-ab84-adaec6ae0e95

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_30.hex_93.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03251
import Theorems.hex_9b.hex_ba.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03252
import Theorems.hex_ab.hex_d4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03253
import Theorems.hex_b1.hex_08.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03254
import Theorems.hex_81.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03255
import Theorems.hex_04.hex_30.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03256
import Theorems.hex_4e.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03257
import Theorems.hex_5e.hex_59.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03258
import Theorems.hex_70.hex_ab.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03259
import Theorems.hex_27.hex_47.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03260
import Theorems.hex_1e.hex_7b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03261
import Theorems.hex_a2.hex_0b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03262
import Theorems.hex_fe.hex_90.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03263
import Theorems.hex_03.hex_bb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03264
import Theorems.hex_94.hex_cb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03265
import Theorems.hex_0a.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03266
import Theorems.hex_00.hex_56.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03267
import Theorems.hex_d6.hex_c5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03268
import Theorems.hex_9d.hex_cc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03269
import Theorems.hex_fd.hex_d0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03270
import Theorems.hex_59.hex_0e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03271
import Theorems.hex_e0.hex_46.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03272
import Theorems.hex_cb.hex_35.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03273
import Theorems.hex_2f.hex_1d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03274
import Theorems.hex_b1.hex_a5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03275
import Theorems.hex_18.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03276
import Theorems.hex_92.hex_ea.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03277
import Theorems.hex_79.hex_a7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03278
import Theorems.hex_d6.hex_4c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03279
import Theorems.hex_ba.hex_a1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03280
import Theorems.hex_d9.hex_36.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03281
import Theorems.hex_74.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03282
import Theorems.hex_92.hex_04.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03283
import Theorems.hex_92.hex_20.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03284
import Theorems.hex_f0.hex_ce.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03285
import Theorems.hex_e5.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03286
import Theorems.hex_25.hex_10.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03287
import Theorems.hex_6b.hex_8e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03288
import Theorems.hex_9d.hex_d1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03289
import Theorems.hex_08.hex_05.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03290
import Theorems.hex_23.hex_37.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03291
import Theorems.hex_98.hex_ba.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03292
import Theorems.hex_8e.hex_d9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03293
import Theorems.hex_79.hex_15.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03294
import Theorems.hex_ea.hex_1a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03295
import Theorems.hex_25.hex_08.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03296
import Theorems.hex_39.hex_e1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03297
import Theorems.hex_f7.hex_a6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03298
import Theorems.hex_b2.hex_eb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03299
import Theorems.hex_c8.hex_27.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03300

theorem solution (n : Nat)
    (hn : 28149319776593 < n) (hupper : n <= 31852221937607) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_29943586640533 : n ≤ 29943586640533 then
    if h_28996737931717 : n ≤ 28996737931717 then
      if h_28569887093177 : n ≤ 28569887093177 then
        if h_28358823807827 : n ≤ 28358823807827 then
          if h_28218981916061 : n ≤ 28218981916061 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03251 n (by omega) (by omega)
          else
            if h_28288816450919 : n ≤ 28288816450919 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03252 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03253 n (by omega) (by omega)
        else
          if h_28429004414507 : n ≤ 28429004414507 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03254 n (by omega) (by omega)
          else
            if h_28499358699743 : n ≤ 28499358699743 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03255 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03256 n (by omega) (by omega)
      else
        if h_28782521237329 : n ≤ 28782521237329 then
          if h_28640590025833 : n ≤ 28640590025833 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03257 n (by omega) (by omega)
          else
            if h_28711467929393 : n ≤ 28711467929393 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03258 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03259 n (by omega) (by omega)
        else
          if h_28853750383343 : n ≤ 28853750383343 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03260 n (by omega) (by omega)
          else
            if h_28925155802797 : n ≤ 28925155802797 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03261 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03262 n (by omega) (by omega)
    else
      if h_29429966171701 : n ≤ 29429966171701 then
        if h_29212548954649 : n ≤ 29212548954649 then
          if h_29068497207623 : n ≤ 29068497207623 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03263 n (by omega) (by omega)
          else
            if h_29140434068771 : n ≤ 29140434068771 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03264 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03265 n (by omega) (by omega)
        else
          if h_29284842305899 : n ≤ 29284842305899 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03266 n (by omega) (by omega)
          else
            if h_29357314563949 : n ≤ 29357314563949 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03267 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03268 n (by omega) (by omega)
      else
        if h_29649001537559 : n ≤ 29649001537559 then
          if h_29502797573177 : n ≤ 29502797573177 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03269 n (by omega) (by omega)
          else
            if h_29575809213133 : n ≤ 29575809213133 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03270 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03271 n (by omega) (by omega)
        else
          if h_29795930029849 : n ≤ 29795930029849 then
            if h_29722374993679 : n ≤ 29722374993679 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03272 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03273 n (by omega) (by omega)
          else
            if h_29869667095253 : n ≤ 29869667095253 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03274 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03275 n (by omega) (by omega)
  else
    if h_30845020108933 : n ≤ 30845020108933 then
      if h_30390961354591 : n ≤ 30390961354591 then
        if h_30166444676369 : n ≤ 30166444676369 then
          if h_30017689117127 : n ≤ 30017689117127 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03276 n (by omega) (by omega)
          else
            if h_30091974977789 : n ≤ 30091974977789 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03277 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03278 n (by omega) (by omega)
        else
          if h_30241098667817 : n ≤ 30241098667817 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03279 n (by omega) (by omega)
          else
            if h_30315937408021 : n ≤ 30315937408021 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03280 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03281 n (by omega) (by omega)
      else
        if h_30617149019971 : n ≤ 30617149019971 then
          if h_30466170965599 : n ≤ 30466170965599 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03282 n (by omega) (by omega)
          else
            if h_30541566700511 : n ≤ 30541566700511 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03283 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03284 n (by omega) (by omega)
        else
          if h_30692918385799 : n ≤ 30692918385799 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03285 n (by omega) (by omega)
          else
            if h_30768875260829 : n ≤ 30768875260829 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03286 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03287 n (by omega) (by omega)
    else
      if h_31305862766911 : n ≤ 31305862766911 then
        if h_31074587150573 : n ≤ 31074587150573 then
          if h_30921353395531 : n ≤ 30921353395531 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03288 n (by omega) (by omega)
          else
            if h_30997875586927 : n ≤ 30997875586927 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03289 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03290 n (by omega) (by omega)
        else
          if h_31151488554931 : n ≤ 31151488554931 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03291 n (by omega) (by omega)
          else
            if h_31228580270057 : n ≤ 31228580270057 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03292 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03293 n (by omega) (by omega)
      else
        if h_31538859674263 : n ≤ 31538859674263 then
          if h_31383336517451 : n ≤ 31383336517451 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03294 n (by omega) (by omega)
          else
            if h_31461001995047 : n ≤ 31461001995047 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03295 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03296 n (by omega) (by omega)
        else
          if h_31695153541201 : n ≤ 31695153541201 then
            if h_31616910030647 : n ≤ 31616910030647 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03297 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03298 n (by omega) (by omega)
          else
            if h_31773590683763 : n ≤ 31773590683763 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03299 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03300 n (by omega) (by omega)
