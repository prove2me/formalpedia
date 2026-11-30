-- Prove2me | solution 1 for SphereOddDegree.sphereOrientation_isEmpty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:01:07.839132+00:00
-- url     : https://prove2.me/submissions/5d027dc2-e5f0-421b-9f30-e5633215e0b9

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Mathlib.Algebra.Category.ModuleCat.Products
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Theorems.hex_eb.hex_ec.Thm_SphereOddDegree_sphereTopHomologyIso_zero_isEmpty

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
noncomputable section
open SphereOddDegree
open Limits
namespace SphereOddDegree
theorem _root_.solution : IsEmpty SphereOrientation := by
  refine ⟨fun o => ?_⟩
  exact sphereTopHomologyIso_zero_isEmpty.false (o.iso 0)
end SphereOddDegree
