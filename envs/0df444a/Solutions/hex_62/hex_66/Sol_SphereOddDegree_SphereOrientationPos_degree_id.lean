-- Prove2me | solution 1 for SphereOddDegree.SphereOrientationPos.degree_id
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:26:30.08094+00:00
-- url     : https://prove2.me/submissions/6c5b8623-f6e6-465e-b0fe-8b740697387f

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Mathlib.Algebra.Category.ModuleCat.Products
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Theorems.hex_fa.hex_1d.Thm_SphereOddDegree_degreeOfIso_id
attribute [local simp] SphereOddDegree.degreeOfIso_id



set_option autoImplicit true
open CategoryTheory AlgebraicTopology
noncomputable section
open SphereOddDegree
open SphereOddDegree.SphereOrientationPos
variable (o : SphereOrientationPos)
namespace SphereOddDegree.SphereOrientationPos
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) :
    o.degree hn (ContinuousMap.id (Sphere n)) = 1 :=
  degreeOfIso_id (o.iso n hn)
end SphereOddDegree.SphereOrientationPos
