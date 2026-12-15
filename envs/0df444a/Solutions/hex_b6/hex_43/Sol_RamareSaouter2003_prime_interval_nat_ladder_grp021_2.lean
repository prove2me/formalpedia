-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp021
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:46.112332+00:00
-- url     : https://prove2.me/submissions/68ed1a0a-055f-4226-ac4b-bab3386224eb

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_3a.hex_bf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01001
import Theorems.hex_4a.hex_db.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01002
import Theorems.hex_d3.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01003
import Theorems.hex_d9.hex_1d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01004
import Theorems.hex_e7.hex_b9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01005
import Theorems.hex_4b.hex_0d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01006
import Theorems.hex_bd.hex_8f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01007
import Theorems.hex_15.hex_be.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01008
import Theorems.hex_02.hex_3b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01009
import Theorems.hex_1b.hex_b4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01010
import Theorems.hex_6b.hex_61.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01011
import Theorems.hex_39.hex_ba.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01012
import Theorems.hex_f3.hex_6f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01013
import Theorems.hex_94.hex_94.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01014
import Theorems.hex_b8.hex_cd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01015
import Theorems.hex_18.hex_27.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01016
import Theorems.hex_9f.hex_27.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01017
import Theorems.hex_38.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01018
import Theorems.hex_aa.hex_eb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01019
import Theorems.hex_d2.hex_9d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01020
import Theorems.hex_9a.hex_4d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01021
import Theorems.hex_7b.hex_8d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01022
import Theorems.hex_cf.hex_1c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01023
import Theorems.hex_50.hex_38.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01024
import Theorems.hex_44.hex_a7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01025
import Theorems.hex_9b.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01026
import Theorems.hex_d3.hex_7a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01027
import Theorems.hex_72.hex_a5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01028
import Theorems.hex_83.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01029
import Theorems.hex_55.hex_82.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01030
import Theorems.hex_3e.hex_43.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01031
import Theorems.hex_7d.hex_8b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01032
import Theorems.hex_c0.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01033
import Theorems.hex_26.hex_cc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01034
import Theorems.hex_d3.hex_fc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01035
import Theorems.hex_b1.hex_8e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01036
import Theorems.hex_f5.hex_e0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01037
import Theorems.hex_9f.hex_0e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01038
import Theorems.hex_14.hex_54.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01039
import Theorems.hex_33.hex_5b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01040
import Theorems.hex_5b.hex_59.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01041
import Theorems.hex_29.hex_a9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01042
import Theorems.hex_6f.hex_18.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01043
import Theorems.hex_32.hex_c7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01044
import Theorems.hex_ad.hex_38.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01045
import Theorems.hex_34.hex_9d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01046
import Theorems.hex_be.hex_ca.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01047
import Theorems.hex_f3.hex_d5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01048
import Theorems.hex_bf.hex_08.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01049
import Theorems.hex_23.hex_3b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01050

theorem solution (n : Nat)
    (hn : 101332544893 < n) (hupper : n <= 114760011811) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_107835538049 : n ≤ 107835538049 then
    if h_104403055457 : n ≤ 104403055457 then
      if h_102856235917 : n ≤ 102856235917 then
        if h_102091521313 : n ≤ 102091521313 then
          if h_101584902173 : n ≤ 101584902173 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01001 n (by omega) (by omega)
          else
            if h_101837893771 : n ≤ 101837893771 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01002 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01003 n (by omega) (by omega)
        else
          if h_102345786373 : n ≤ 102345786373 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01004 n (by omega) (by omega)
          else
            if h_102600690701 : n ≤ 102600690701 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01005 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01006 n (by omega) (by omega)
      else
        if h_103626732593 : n ≤ 103626732593 then
          if h_103112423551 : n ≤ 103112423551 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01007 n (by omega) (by omega)
          else
            if h_103369255177 : n ≤ 103369255177 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01008 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01009 n (by omega) (by omega)
        else
          if h_103884857393 : n ≤ 103884857393 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01010 n (by omega) (by omega)
          else
            if h_104143631107 : n ≤ 104143631107 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01011 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01012 n (by omega) (by omega)
    else
      if h_105973358207 : n ≤ 105973358207 then
        if h_105185249111 : n ≤ 105185249111 then
          if h_104663132173 : n ≤ 104663132173 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01013 n (by omega) (by omega)
          else
            if h_104923862839 : n ≤ 104923862839 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01014 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01015 n (by omega) (by omega)
        else
          if h_105447292637 : n ≤ 105447292637 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01016 n (by omega) (by omega)
          else
            if h_105709995113 : n ≤ 105709995113 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01017 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01018 n (by omega) (by omega)
      else
        if h_106767427787 : n ≤ 106767427787 then
          if h_106237383533 : n ≤ 106237383533 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01019 n (by omega) (by omega)
          else
            if h_106502072839 : n ≤ 106502072839 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01020 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01021 n (by omega) (by omega)
        else
          if h_107300141471 : n ≤ 107300141471 then
            if h_107033450123 : n ≤ 107033450123 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01022 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01023 n (by omega) (by omega)
          else
            if h_107567503513 : n ≤ 107567503513 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01024 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01025 n (by omega) (by omega)
  else
    if h_111105027617 : n ≤ 111105027617 then
      if h_109457962139 : n ≤ 109457962139 then
        if h_108643693259 : n ≤ 108643693259 then
          if h_108104246713 : n ≤ 108104246713 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01026 n (by omega) (by omega)
          else
            if h_108373631237 : n ≤ 108373631237 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01027 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01028 n (by omega) (by omega)
        else
          if h_108914434619 : n ≤ 108914434619 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01029 n (by omega) (by omega)
          else
            if h_109185856991 : n ≤ 109185856991 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01030 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01031 n (by omega) (by omega)
      else
        if h_110278391191 : n ≤ 110278391191 then
          if h_109730751679 : n ≤ 109730751679 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01032 n (by omega) (by omega)
          else
            if h_110004227461 : n ≤ 110004227461 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01033 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01034 n (by omega) (by omega)
        else
          if h_110553244661 : n ≤ 110553244661 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01035 n (by omega) (by omega)
          else
            if h_110828789507 : n ≤ 110828789507 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01036 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01037 n (by omega) (by omega)
    else
      if h_112777112527 : n ≤ 112777112527 then
        if h_111937918849 : n ≤ 111937918849 then
          if h_111381960733 : n ≤ 111381960733 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01038 n (by omega) (by omega)
          else
            if h_111659590529 : n ≤ 111659590529 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01039 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01040 n (by omega) (by omega)
        else
          if h_112216947443 : n ≤ 112216947443 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01041 n (by omega) (by omega)
          else
            if h_112496678089 : n ≤ 112496678089 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01042 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01043 n (by omega) (by omega)
      else
        if h_113622656767 : n ≤ 113622656767 then
          if h_113058252611 : n ≤ 113058252611 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c01044 n (by omega) (by omega)
          else
            if h_113340100141 : n ≤ 113340100141 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01045 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01046 n (by omega) (by omega)
        else
          if h_114189905051 : n ≤ 114189905051 then
            if h_113905924507 : n ≤ 113905924507 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01047 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01048 n (by omega) (by omega)
          else
            if h_114474600193 : n ≤ 114474600193 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c01049 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c01050 n (by omega) (by omega)
