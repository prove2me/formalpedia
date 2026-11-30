-- Prove2me | solution 1 for QseriesFormalization.Ch10.B_coeff_ne_zero_at_split_prime
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:53:00.27377+00:00
-- url     : https://prove2.me/submissions/8e44734c-a32f-44d9-8de0-9ad32bf874c4

import Definitions.hex_b8.hex_0e.Def_QseriesFormalization_Ch10_BadClass
import Mathlib.Data.ZMod.Basic
import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Theorems.hex_00.hex_d4.Thm_QseriesFormalization_Ch10_splitPrimeCert_at_least_one_contributes

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution
    {p : Nat} (sp : SplitPrimeCert p) (c : SectorCert sp.π) :
    Contributes sp.π c ∨
      Contributes (PhiInt.star sp.π) (reflectedSectorCert sp.π c) :=
  splitPrimeCert_at_least_one_contributes sp c
end QseriesFormalization.Ch10
