-- Prove2me | solution 1 for P2M_SphereOddDegree_sphere0_singularHomology__isZero_e9fcba8a3b33
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:40:54.374609+00:00
-- url     : https://prove2.me/submissions/c37ca7d9-ad4e-48aa-9d15-f32f386d4e17

import Definitions.hex_7e.hex_d2.Def_NRR_OddSphereDegree_AlgebraicTopology_Degree
import Definitions.hex_e8.hex_19.Def_NRR_OddSphereDegree_RPnLowDimensional
import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (k : ℕ) (hk : k ≠ 0) :
    Limits.IsZero (sphereHomologyℤ k 0) :=
  AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat ℤ) k (ModuleCat.of ℤ ℤ) (TopCat.sphere.{0} 0) hk
end SphereOddDegree
