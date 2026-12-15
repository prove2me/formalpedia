-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp167
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:00.367376+00:00
-- url     : https://prove2.me/submissions/2b8d0107-b4c2-4987-8675-5f89f313f5a8

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_ac.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08277
import Theorems.hex_12.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08278
import Theorems.hex_bf.hex_b6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08279
import Theorems.hex_dc.hex_42.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08280
import Theorems.hex_65.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08281
import Theorems.hex_20.hex_f1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08282
import Theorems.hex_35.hex_ae.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08283
import Theorems.hex_4f.hex_db.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08284
import Theorems.hex_09.hex_86.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08285
import Theorems.hex_29.hex_51.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08286
import Theorems.hex_22.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08287
import Theorems.hex_df.hex_e2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08288
import Theorems.hex_05.hex_65.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08289
import Theorems.hex_8f.hex_82.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08290
import Theorems.hex_d3.hex_55.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08291
import Theorems.hex_e6.hex_b1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08292
import Theorems.hex_53.hex_5b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08293
import Theorems.hex_5c.hex_01.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08294
import Theorems.hex_ad.hex_2e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08295
import Theorems.hex_70.hex_a6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08296
import Theorems.hex_d4.hex_ba.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08297
import Theorems.hex_32.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08298
import Theorems.hex_24.hex_6a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08299
import Theorems.hex_3c.hex_45.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08300
import Theorems.hex_4b.hex_24.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08301
import Theorems.hex_2b.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08302
import Theorems.hex_c7.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08303
import Theorems.hex_7b.hex_08.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08304
import Theorems.hex_ce.hex_ec.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08305
import Theorems.hex_fc.hex_f4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08306
import Theorems.hex_04.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08307
import Theorems.hex_ac.hex_c7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08308
import Theorems.hex_8d.hex_85.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08309
import Theorems.hex_46.hex_ab.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08310
import Theorems.hex_1f.hex_4a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08311
import Theorems.hex_9f.hex_7d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08312
import Theorems.hex_4a.hex_3c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08313
import Theorems.hex_d8.hex_b9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08314
import Theorems.hex_06.hex_68.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08315
import Theorems.hex_1f.hex_99.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08316
import Theorems.hex_d4.hex_f3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08317
import Theorems.hex_e6.hex_7e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08318
import Theorems.hex_6c.hex_66.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08319
import Theorems.hex_15.hex_37.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08320
import Theorems.hex_a1.hex_a6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08321
import Theorems.hex_32.hex_0a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08322
import Theorems.hex_72.hex_f4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08323
import Theorems.hex_8e.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08324
import Theorems.hex_f7.hex_f5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08325

theorem solution (n : Nat)
    (hn : 30299003920194604927 < n) (hupper : n <= 34149953953884191081) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_32127652585792731307 : n ≤ 32127652585792731307 then
    if h_31199934719042324693 : n ≤ 31199934719042324693 then
      if h_30746169800901746707 : n ≤ 30746169800901746707 then
        if h_30521768037615163987 : n ≤ 30521768037615163987 then
          if h_30373077274018249097 : n ≤ 30373077274018249097 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08277 n (by omega) (by omega)
          else
            if h_30447331898486849693 : n ≤ 30447331898486849693 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08278 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08279 n (by omega) (by omega)
        else
          if h_30596386222715308841 : n ≤ 30596386222715308841 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08280 n (by omega) (by omega)
          else
            if h_30671186776884201901 : n ≤ 30671186776884201901 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08281 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08282 n (by omega) (by omega)
      else
        if h_30972220839801428287 : n ≤ 30972220839801428287 then
          if h_30821336362258852103 : n ≤ 30821336362258852103 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08283 n (by omega) (by omega)
          else
            if h_30896686896620939497 : n ≤ 30896686896620939497 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08284 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08285 n (by omega) (by omega)
        else
          if h_31047940199258264467 : n ≤ 31047940199258264467 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08286 n (by omega) (by omega)
          else
            if h_31123844623510846919 : n ≤ 31123844623510846919 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08287 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08288 n (by omega) (by omega)
    else
      if h_31660395966971661017 : n ≤ 31660395966971661017 then
        if h_31429322065329816007 : n ≤ 31429322065329816007 then
          if h_31276210828332175073 : n ≤ 31276210828332175073 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08289 n (by omega) (by omega)
          else
            if h_31352672875641457103 : n ≤ 31352672875641457103 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08290 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08291 n (by omega) (by omega)
        else
          if h_31506158672604782317 : n ≤ 31506158672604782317 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08292 n (by omega) (by omega)
          else
            if h_31583183221024798607 : n ≤ 31583183221024798607 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08293 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08294 n (by omega) (by omega)
      else
        if h_31893168722975438299 : n ≤ 31893168722975438299 then
          if h_31737797826849859417 : n ≤ 31737797826849859417 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08295 n (by omega) (by omega)
          else
            if h_31815388596414731881 : n ≤ 31815388596414731881 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08296 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08297 n (by omega) (by omega)
        else
          if h_31971139355643410651 : n ≤ 31971139355643410651 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08298 n (by omega) (by omega)
          else
            if h_32049300685020909161 : n ≤ 32049300685020909161 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08299 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08300 n (by omega) (by omega)
  else
    if h_33082958423379635027 : n ≤ 33082958423379635027 then
      if h_32601806304409403689 : n ≤ 32601806304409403689 then
        if h_32363861091034795643 : n ≤ 32363861091034795643 then
          if h_32206196778644086879 : n ≤ 32206196778644086879 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08301 n (by omega) (by omega)
          else
            if h_32284932765857502037 : n ≤ 32284932765857502037 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08302 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08303 n (by omega) (by omega)
        else
          if h_32442982676741922193 : n ≤ 32442982676741922193 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08304 n (by omega) (by omega)
          else
            if h_32522297454592780883 : n ≤ 32522297454592780883 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08305 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08306 n (by omega) (by omega)
      else
        if h_32841501256956795737 : n ≤ 32841501256956795737 then
          if h_32681509684494377983 : n ≤ 32681509684494377983 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08307 n (by omega) (by omega)
          else
            if h_32761407757022199139 : n ≤ 32761407757022199139 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08308 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08309 n (by omega) (by omega)
        else
          if h_32921790576741628841 : n ≤ 32921790576741628841 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08310 n (by omega) (by omega)
          else
            if h_33002276041096179599 : n ≤ 33002276041096179599 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08311 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08312 n (by omega) (by omega)
    else
      if h_33571211078879503109 : n ≤ 33571211078879503109 then
        if h_33326190307827549751 : n ≤ 33326190307827549751 then
          if h_33163837611745025123 : n ≤ 33163837611745025123 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08313 n (by omega) (by omega)
          else
            if h_33244914900862204283 : n ≤ 33244914900862204283 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08314 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08315 n (by omega) (by omega)
        else
          if h_33407664611279167421 : n ≤ 33407664611279167421 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08316 n (by omega) (by omega)
          else
            if h_33489337956297305009 : n ≤ 33489337956297305009 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08317 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08318 n (by omega) (by omega)
      else
        if h_33818033086347811421 : n ≤ 33818033086347811421 then
          if h_33653284297756459849 : n ≤ 33653284297756459849 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c08319 n (by omega) (by omega)
          else
            if h_33735558270940069171 : n ≤ 33735558270940069171 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08320 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08321 n (by omega) (by omega)
        else
          if h_33983588243979899633 : n ≤ 33983588243979899633 then
            if h_33900709810578038083 : n ≤ 33900709810578038083 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08322 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08323 n (by omega) (by omega)
          else
            if h_34066669675384458641 : n ≤ 34066669675384458641 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c08324 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c08325 n (by omega) (by omega)
