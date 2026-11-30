-- Prove2me | solution 1 for SphereOddDegree.SphereOrientationPos.degree_well_defined
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:51:57.499499+00:00
-- url     : https://prove2.me/submissions/3e61402d-e046-4d68-9938-736501437bb2

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Mathlib.Algebra.Category.ModuleCat.Products
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Theorems.hex_d5.hex_11.Thm_SphereOddDegree_degreeOfIso_well_defined


set_option autoImplicit true
open CategoryTheory AlgebraicTopology
noncomputable section
open SphereOddDegree
open SphereOddDegree.SphereOrientationPos
variable (o : SphereOrientationPos)
namespace SphereOddDegree.SphereOrientationPos
theorem _root_.solution (o' : SphereOrientationPos) {n : ℕ} (hn : 1 ≤ n)
    (f : C(Sphere n, Sphere n)) : o.degree hn f = o'.degree hn f :=
  degreeOfIso_well_defined (o.iso n hn) (o'.iso n hn) f
end SphereOddDegree.SphereOrientationPos
