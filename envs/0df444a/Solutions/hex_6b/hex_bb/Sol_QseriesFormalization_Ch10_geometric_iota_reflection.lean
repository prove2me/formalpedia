-- Prove2me | solution 1 for QseriesFormalization.Ch10.geometric_iota_reflection
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:33:44.41534+00:00
-- url     : https://prove2.me/submissions/36c3ff93-721a-4409-b2ad-54a8f9e280fa

import Definitions.hex_e2.hex_10.Def_QseriesFormalization_Ch10_PrimeClassDistinct
import Mathlib.Tactic
import Definitions.hex_bd.hex_98.Def_QseriesFormalization_Ch10_PrimeExactCount
import Theorems.hex_70.hex_23.Thm_QseriesFormalization_Ch10_GeometricSectorCert_toSectorCert_reflected
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm
import Theorems.hex_79.hex_7d.Thm_QseriesFormalization_Ch10_iota_reflection


set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int))
    (c : GeometricSectorCert x) :
    iotaCert (PhiInt.star x) c.reflected.toSectorCert =
      -iotaCert x c.toSectorCert - 1 := by
  have hx : toF4 x ≠ (0, 0) :=
    split_prime_mod2_nonzero hp hp10 (Or.inr hnorm)
  rw [c.toSectorCert_reflected]
  exact iota_reflection x c.toSectorCert hx
end QseriesFormalization.Ch10
