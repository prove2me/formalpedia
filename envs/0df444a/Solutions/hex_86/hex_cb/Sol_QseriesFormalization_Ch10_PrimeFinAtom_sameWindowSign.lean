-- Prove2me | solution 1 for QseriesFormalization.Ch10.PrimeFinAtom.sameWindowSign
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:59:01.555211+00:00
-- url     : https://prove2.me/submissions/ea7cef75-57b2-48d2-a2c1-a89acbc8e456

import Definitions.hex_75.hex_9f.Def_QseriesFormalization_Ch10_GeometricReflection
import Definitions.hex_d5.hex_79.Def_QseriesFormalization_Ch10_PrimeBridge
import Mathlib.Tactic
import Definitions.hex_f1.hex_c5.Def_QseriesFormalization_Ch10_PrimeFiniteAtoms
import Theorems.hex_60.hex_4d.Thm_QseriesFormalization_Ch10_PrimeFinAtom_spec
import Theorems.hex_3c.hex_0c.Thm_QseriesFormalization_Ch10_sameWindowSign_beta_of_inCones


set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PrimeFinAtom
namespace QseriesFormalization.Ch10.PrimeFinAtom
theorem _root_.solution {N : Nat} (a : PrimeFinAtom N) :
    SameWindowSign a.beta := by
  exact sameWindowSign_beta_of_inCones (spec a).1
end QseriesFormalization.Ch10.PrimeFinAtom
