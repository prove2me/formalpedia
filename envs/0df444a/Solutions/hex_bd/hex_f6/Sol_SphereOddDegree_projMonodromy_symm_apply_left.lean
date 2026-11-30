-- Prove2me | solution 1 for SphereOddDegree.projMonodromy_symm_apply_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:55:12.514236+00:00
-- url     : https://prove2.me/submissions/0eea5407-fa88-433d-8700-ac917641a51f

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy

set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) {x y : RP n}
    (γ : Path.Homotopic.Quotient x y) (e : proj n ⁻¹' {x}) :
    projMonodromy n γ.symm (projMonodromy n γ e) = e := by
  rw [← projMonodromy_trans_apply, Path.Homotopic.Quotient.trans_symm,
    projMonodromy_refl_apply]
end SphereOddDegree
