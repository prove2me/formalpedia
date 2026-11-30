-- Prove2me | solution 1 for P2M_SphereOddDegree___up_nat_cd9fe0aa319d
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:35:25.045114+00:00
-- url     : https://prove2.me/submissions/fa87d40d-cfaf-430c-9acd-f6df81577618

import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Definitions.hex_22.hex_52.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductScaffolding

set_option autoImplicit true
open CategoryTheory MonoidalCategory Limits
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) : (ComplexShape.up ℕ).ε n = (-1 : ℤˣ) ^ n := rfl
end SphereOddDegree
