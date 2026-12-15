-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp069
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:13:33.963182+00:00
-- url     : https://prove2.me/submissions/c360576e-478a-4366-bded-3e925d84af43

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_29.hex_71.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03401
import Theorems.hex_12.hex_bc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03402
import Theorems.hex_d0.hex_a6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03403
import Theorems.hex_13.hex_95.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03404
import Theorems.hex_f2.hex_d1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03405
import Theorems.hex_5e.hex_3e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03406
import Theorems.hex_b0.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03407
import Theorems.hex_dc.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03408
import Theorems.hex_a1.hex_f0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03409
import Theorems.hex_b3.hex_e6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03410
import Theorems.hex_50.hex_03.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03411
import Theorems.hex_f7.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03412
import Theorems.hex_4e.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03413
import Theorems.hex_5e.hex_71.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03414
import Theorems.hex_cd.hex_d5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03415
import Theorems.hex_9d.hex_16.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03416
import Theorems.hex_6c.hex_76.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03417
import Theorems.hex_74.hex_52.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03418
import Theorems.hex_b4.hex_6b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03419
import Theorems.hex_9f.hex_d8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03420
import Theorems.hex_90.hex_c7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03421
import Theorems.hex_37.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03422
import Theorems.hex_d5.hex_a9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03423
import Theorems.hex_4a.hex_5f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03424
import Theorems.hex_92.hex_d3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03425
import Theorems.hex_98.hex_6a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03426
import Theorems.hex_60.hex_fb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03427
import Theorems.hex_94.hex_1d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03428
import Theorems.hex_b3.hex_8b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03429
import Theorems.hex_d0.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03430
import Theorems.hex_32.hex_50.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03431
import Theorems.hex_ec.hex_3b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03432
import Theorems.hex_58.hex_ba.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03433
import Theorems.hex_d7.hex_6f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03434
import Theorems.hex_e8.hex_b0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03435
import Theorems.hex_1a.hex_66.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03436
import Theorems.hex_24.hex_ab.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03437
import Theorems.hex_0a.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03438
import Theorems.hex_7f.hex_a7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03439
import Theorems.hex_d5.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03440
import Theorems.hex_19.hex_69.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03441
import Theorems.hex_96.hex_d1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03442
import Theorems.hex_0a.hex_b3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03443
import Theorems.hex_ac.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03444
import Theorems.hex_6e.hex_0e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03445
import Theorems.hex_35.hex_15.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03446
import Theorems.hex_e5.hex_56.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03447
import Theorems.hex_9e.hex_8e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03448
import Theorems.hex_0d.hex_1b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03449
import Theorems.hex_3a.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c03450

theorem solution (n : Nat)
    (hn : 40783396349303 < n) (hupper : n <= 46148248066457) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_43382972370511 : n ≤ 43382972370511 then
    if h_42011155698049 : n ≤ 42011155698049 then
      if h_41392724166617 : n ≤ 41392724166617 then
        if h_41086930716071 : n ≤ 41086930716071 then
          if h_40884324495037 : n ≤ 40884324495037 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03401 n (by omega) (by omega)
          else
            if h_40985502411233 : n ≤ 40985502411233 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03402 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03403 n (by omega) (by omega)
        else
          if h_41188610029267 : n ≤ 41188610029267 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03404 n (by omega) (by omega)
          else
            if h_41290540971943 : n ≤ 41290540971943 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03405 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03406 n (by omega) (by omega)
      else
        if h_41700793514591 : n ≤ 41700793514591 then
          if h_41495160237877 : n ≤ 41495160237877 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03407 n (by omega) (by omega)
          else
            if h_41597849811431 : n ≤ 41597849811431 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03408 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03409 n (by omega) (by omega)
        else
          if h_41803991976119 : n ≤ 41803991976119 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03410 n (by omega) (by omega)
          else
            if h_41907445826689 : n ≤ 41907445826689 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03411 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03412 n (by omega) (by omega)
    else
      if h_42638826958667 : n ≤ 42638826958667 then
        if h_42323827782361 : n ≤ 42323827782361 then
          if h_42115122224183 : n ≤ 42115122224183 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03413 n (by omega) (by omega)
          else
            if h_42219346040041 : n ≤ 42219346040041 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03414 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03415 n (by omega) (by omega)
        else
          if h_42428568089429 : n ≤ 42428568089429 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03416 n (by omega) (by omega)
          else
            if h_42533567601067 : n ≤ 42533567601067 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03417 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03418 n (by omega) (by omega)
      else
        if h_42956170546969 : n ≤ 42956170546969 then
          if h_42744346805627 : n ≤ 42744346805627 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03419 n (by omega) (by omega)
          else
            if h_42850127786317 : n ≤ 42850127786317 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03420 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03421 n (by omega) (by omega)
        else
          if h_43169044001089 : n ≤ 43169044001089 then
            if h_43062475735229 : n ≤ 43062475735229 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03422 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03423 n (by omega) (by omega)
          else
            if h_43275875995321 : n ≤ 43275875995321 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03424 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03425 n (by omega) (by omega)
  else
    if h_44688990375149 : n ≤ 44688990375149 then
      if h_44031139375471 : n ≤ 44031139375471 then
        if h_43705854332843 : n ≤ 43705854332843 then
          if h_43490333780969 : n ≤ 43490333780969 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03426 n (by omega) (by omega)
          else
            if h_43597960882529 : n ≤ 43597960882529 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03427 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03428 n (by omega) (by omega)
        else
          if h_43814014791031 : n ≤ 43814014791031 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03429 n (by omega) (by omega)
          else
            if h_43922442917737 : n ≤ 43922442917737 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03430 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03431 n (by omega) (by omega)
      else
        if h_44358845383499 : n ≤ 44358845383499 then
          if h_44140104828301 : n ≤ 44140104828301 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03432 n (by omega) (by omega)
          else
            if h_44249339941847 : n ≤ 44249339941847 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03433 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03434 n (by omega) (by omega)
        else
          if h_44468621822227 : n ≤ 44468621822227 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03435 n (by omega) (by omega)
          else
            if h_44578669928659 : n ≤ 44578669928659 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03436 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03437 n (by omega) (by omega)
    else
      if h_45356670053537 : n ≤ 45356670053537 then
        if h_45021592502741 : n ≤ 45021592502741 then
          if h_44799583835597 : n ≤ 44799583835597 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03438 n (by omega) (by omega)
          else
            if h_44910450985661 : n ≤ 44910450985661 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03439 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03440 n (by omega) (by omega)
        else
          if h_45133009065637 : n ≤ 45133009065637 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03441 n (by omega) (by omega)
          else
            if h_45244701355241 : n ≤ 45244701355241 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03442 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03443 n (by omega) (by omega)
      else
        if h_45694241451647 : n ≤ 45694241451647 then
          if h_45468915845053 : n ≤ 45468915845053 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c03444 n (by omega) (by omega)
          else
            if h_45581439415247 : n ≤ 45581439415247 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03445 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03446 n (by omega) (by omega)
        else
          if h_45920683681003 : n ≤ 45920683681003 then
            if h_45807322643323 : n ≤ 45807322643323 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03447 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03448 n (by omega) (by omega)
          else
            if h_46034325257233 : n ≤ 46034325257233 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c03449 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c03450 n (by omega) (by omega)
