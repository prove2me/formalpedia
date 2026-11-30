-- Prove2me | solution 1 for QseriesFormalization.Ch10.prime_BCoeff_natAbs_eq_two_iff_iota_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:22:54.361663+00:00
-- url     : https://prove2.me/submissions/8a760265-dbcd-426b-9592-e20f0aa219b1

import Definitions.hex_52.hex_3b.Def_QseriesFormalization_Ch10_PrimeSignCoherence
import Definitions.hex_ab.hex_76.Def_QseriesFormalization_Ch10_PrimeIdealInvariant
import Mathlib.Tactic
import Definitions.hex_af.hex_5d.Def_QseriesFormalization_Ch10_PrimeCoefficientTheorem
import Theorems.hex_40.hex_7d.Thm_QseriesFormalization_Ch10_BCoeff_natAbs_eq_atomCount_at_prime
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm
import Theorems.hex_3f.hex_04.Thm_QseriesFormalization_Ch10_atomCount_eq_two_iff_iota_eq_one


set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int))
    (c : GeometricSectorCert x)
    (o : OrientedSectorNormalization (p := p) x c)
    (ostar : OrientedSectorNormalization (p := p)
      (PhiInt.star x) c.reflected) :
    (BCoeff ((p - 1) / 10)).natAbs = 2 ↔
      iotaCert x c.toSectorCert = 1 := by
  rw [BCoeff_natAbs_eq_atomCount_at_prime hp hp10 hnorm c o ostar]
  exact atomCount_eq_two_iff_iota_eq_one hp hp10 hnorm c o ostar
end QseriesFormalization.Ch10
