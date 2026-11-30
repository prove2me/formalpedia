-- Prove2me | solution 1 for SphereOddDegree.proj_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:38:33.191053+00:00
-- url     : https://prove2.me/submissions/508d4557-9602-4f77-9872-63e7efa664b7

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} {x y : Sphere n} :
    proj n y = proj n x ↔ y = x ∨ y = -x :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
end SphereOddDegree
