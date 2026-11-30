-- Prove2me | solution 1 for SphereOddDegree.cochainPow_fixedZMod2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:11:28.451349+00:00
-- url     : https://prove2.me/submissions/55377c80-1116-4ad9-9d56-f3fe3faebce2

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers
import Theorems.hex_0d.hex_03.Thm_SphereOddDegree_cochainPow_fixed

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {X : TopCat.{0}} (f : X ⟶ X)
    (φ : singularCochainGroup (ZMod 2) X 1) (hφ : cochainPullback f 1 φ = φ) (n : ℕ) :
    cochainPullback f n (cochainPowZMod2 φ n) = cochainPowZMod2 φ n :=
  cochainPow_fixed f φ hφ n
end SphereOddDegree
