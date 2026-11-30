-- Prove2me | solution 1 for SphereOddDegree.projMonodromy_map
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:51:38.288262+00:00
-- url     : https://prove2.me/submissions/29a3c9a5-60ab-4b37-9b91-7ab652e4896a

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
import Theorems.hex_77.hex_d2.Thm_SphereOddDegree_proj_isCoveringMap


set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) {a b : Sphere n} (γ : Path.Homotopic.Quotient a b) :
    projMonodromy n (γ.map ⟨proj n, (proj_isCoveringMap n).continuous⟩) ⟨a, rfl⟩ = ⟨b, rfl⟩ :=
  (proj_isCoveringMap n).monodromy_map γ
end SphereOddDegree
