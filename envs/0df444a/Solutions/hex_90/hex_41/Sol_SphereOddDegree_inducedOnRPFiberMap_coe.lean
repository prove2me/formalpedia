-- Prove2me | solution 1 for SphereOddDegree.inducedOnRPFiberMap_coe
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:55:15.09681+00:00
-- url     : https://prove2.me/submissions/5259f830-9baf-4e16-b855-962123de647f

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy

set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) (f : C(Sphere n, Sphere n))
    (hf : IsOddMap f) {q : RP n} (e : proj n ⁻¹' {q}) :
    (inducedOnRPFiberMap n f hf e : Sphere n) = f e.1 := rfl
end SphereOddDegree
