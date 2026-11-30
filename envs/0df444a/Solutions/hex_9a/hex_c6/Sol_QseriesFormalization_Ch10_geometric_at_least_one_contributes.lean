-- Prove2me | solution 1 for QseriesFormalization.Ch10.geometric_at_least_one_contributes
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:14:28.852544+00:00
-- url     : https://prove2.me/submissions/61e9ed22-968f-4742-a6bf-aa868b53a2f3

import Definitions.hex_f1.hex_c5.Def_QseriesFormalization_Ch10_PrimeFiniteAtoms
import Mathlib.Tactic
import Definitions.hex_84.hex_2b.Def_QseriesFormalization_Ch10_PrimeClassBridge
import Theorems.hex_70.hex_23.Thm_QseriesFormalization_Ch10_GeometricSectorCert_toSectorCert_reflected
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm
import Theorems.hex_a9.hex_59.Thm_QseriesFormalization_Ch10_at_least_one_contributes


set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int))
    (c : GeometricSectorCert x) :
    Contributes x c.toSectorCert ∨
      Contributes (PhiInt.star x) c.reflected.toSectorCert := by
  have hx : toF4 x ≠ (0, 0) :=
    split_prime_mod2_nonzero hp hp10 (Or.inr hnorm)
  have h := at_least_one_contributes x c.toSectorCert hx
  rw [← c.toSectorCert_reflected] at h
  exact h
end QseriesFormalization.Ch10
