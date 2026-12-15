-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp047
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:08.890566+00:00
-- url     : https://prove2.me/submissions/2036d8ad-2c45-48cc-8284-919e01eea48f

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_0b.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02301
import Theorems.hex_78.hex_d8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02302
import Theorems.hex_48.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02303
import Theorems.hex_5f.hex_46.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02304
import Theorems.hex_9a.hex_9a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02305
import Theorems.hex_ac.hex_b2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02306
import Theorems.hex_fb.hex_f3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02307
import Theorems.hex_5e.hex_ba.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02308
import Theorems.hex_19.hex_6a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02309
import Theorems.hex_a2.hex_77.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02310
import Theorems.hex_3f.hex_de.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02311
import Theorems.hex_8a.hex_09.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02312
import Theorems.hex_47.hex_48.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02313
import Theorems.hex_78.hex_64.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02314
import Theorems.hex_1e.hex_98.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02315
import Theorems.hex_1c.hex_85.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02316
import Theorems.hex_4c.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02317
import Theorems.hex_ce.hex_cc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02318
import Theorems.hex_58.hex_11.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02319
import Theorems.hex_95.hex_3f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02320
import Theorems.hex_6b.hex_48.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02321
import Theorems.hex_3b.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02322
import Theorems.hex_ea.hex_c4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02323
import Theorems.hex_37.hex_9d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02324
import Theorems.hex_36.hex_30.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02325
import Theorems.hex_8f.hex_3a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02326
import Theorems.hex_36.hex_1d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02327
import Theorems.hex_b9.hex_25.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02328
import Theorems.hex_7e.hex_6c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02329
import Theorems.hex_90.hex_dd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02330
import Theorems.hex_83.hex_7b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02331
import Theorems.hex_22.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02332
import Theorems.hex_8a.hex_f2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02333
import Theorems.hex_65.hex_0f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02334
import Theorems.hex_ed.hex_dd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02335
import Theorems.hex_b1.hex_96.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02336
import Theorems.hex_77.hex_ab.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02337
import Theorems.hex_f3.hex_2f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02338
import Theorems.hex_23.hex_20.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02339
import Theorems.hex_27.hex_7d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02340
import Theorems.hex_10.hex_88.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02341
import Theorems.hex_3d.hex_5a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02342
import Theorems.hex_e4.hex_e7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02343
import Theorems.hex_db.hex_47.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02344
import Theorems.hex_20.hex_3c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02345
import Theorems.hex_02.hex_09.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02346
import Theorems.hex_47.hex_84.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02347
import Theorems.hex_d8.hex_09.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02348
import Theorems.hex_dd.hex_68.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02349
import Theorems.hex_76.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02350

theorem solution (n : Nat)
    (hn : 2681425988221 < n) (hupper : n <= 3042386133557) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_2856252699667 : n ≤ 2856252699667 then
    if h_2763972959471 : n ≤ 2763972959471 then
      if h_2722388337239 : n ≤ 2722388337239 then
        if h_2701829960677 : n ≤ 2701829960677 then
          if h_2688210227777 : n ≤ 2688210227777 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02301 n (by omega) (by omega)
          else
            if h_2695011537697 : n ≤ 2695011537697 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02302 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02303 n (by omega) (by omega)
        else
          if h_2708665539647 : n ≤ 2708665539647 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02304 n (by omega) (by omega)
          else
            if h_2715518317541 : n ≤ 2715518317541 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02305 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02306 n (by omega) (by omega)
      else
        if h_2743102280027 : n ≤ 2743102280027 then
          if h_2729275642109 : n ≤ 2729275642109 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02307 n (by omega) (by omega)
          else
            if h_2736180275263 : n ≤ 2736180275263 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02308 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02309 n (by omega) (by omega)
        else
          if h_2750041699921 : n ≤ 2750041699921 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02310 n (by omega) (by omega)
          else
            if h_2756998578533 : n ≤ 2756998578533 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02311 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02312 n (by omega) (by omega)
    else
      if h_2806189254469 : n ≤ 2806189254469 then
        if h_2785001554837 : n ≤ 2785001554837 then
          if h_2770964886467 : n ≤ 2770964886467 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02313 n (by omega) (by omega)
          else
            if h_2777974403639 : n ≤ 2777974403639 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02314 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02315 n (by omega) (by omega)
        else
          if h_2792046384227 : n ≤ 2792046384227 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02316 n (by omega) (by omega)
          else
            if h_2799108935989 : n ≤ 2799108935989 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02317 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02318 n (by omega) (by omega)
      else
        if h_2827537255141 : n ≤ 2827537255141 then
          if h_2813287384099 : n ≤ 2813287384099 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02319 n (by omega) (by omega)
          else
            if h_2820403369361 : n ≤ 2820403369361 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02320 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02321 n (by omega) (by omega)
        else
          if h_2841858907171 : n ≤ 2841858907171 then
            if h_2834689086197 : n ≤ 2834689086197 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02322 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02323 n (by omega) (by omega)
          else
            if h_2849046763291 : n ≤ 2849046763291 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02324 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02325 n (by omega) (by omega)
  else
    if h_2944150766059 : n ≤ 2944150766059 then
      if h_2899870542311 : n ≤ 2899870542311 then
        if h_2877979442699 : n ≤ 2877979442699 then
          if h_2863476761477 : n ≤ 2863476761477 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02326 n (by omega) (by omega)
          else
            if h_2870718993937 : n ≤ 2870718993937 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02327 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02328 n (by omega) (by omega)
        else
          if h_2885258153233 : n ≤ 2885258153233 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02329 n (by omega) (by omega)
          else
            if h_2892555171113 : n ≤ 2892555171113 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02330 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02331 n (by omega) (by omega)
      else
        if h_2921927234983 : n ≤ 2921927234983 then
          if h_2907204312671 : n ≤ 2907204312671 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02332 n (by omega) (by omega)
          else
            if h_2914556528167 : n ≤ 2914556528167 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02333 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02334 n (by omega) (by omega)
        else
          if h_2929316479301 : n ≤ 2929316479301 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02335 n (by omega) (by omega)
          else
            if h_2936724307537 : n ≤ 2936724307537 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02336 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02337 n (by omega) (by omega)
    else
      if h_2989103373257 : n ≤ 2989103373257 then
        if h_2966542390789 : n ≤ 2966542390789 then
          if h_2951595901693 : n ≤ 2951595901693 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02338 n (by omega) (by omega)
          else
            if h_2959059760981 : n ≤ 2959059760981 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02339 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02340 n (by omega) (by omega)
        else
          if h_2974043838001 : n ≤ 2974043838001 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02341 n (by omega) (by omega)
          else
            if h_2981564149819 : n ≤ 2981564149819 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02342 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02343 n (by omega) (by omega)
      else
        if h_3011834987443 : n ≤ 3011834987443 then
          if h_2996661555739 : n ≤ 2996661555739 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02344 n (by omega) (by omega)
          else
            if h_3004238744641 : n ≤ 3004238744641 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02345 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02346 n (by omega) (by omega)
        else
          if h_3027084825559 : n ≤ 3027084825559 then
            if h_3019450331813 : n ≤ 3019450331813 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02347 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02348 n (by omega) (by omega)
          else
            if h_3034730287891 : n ≤ 3034730287891 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02349 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02350 n (by omega) (by omega)
