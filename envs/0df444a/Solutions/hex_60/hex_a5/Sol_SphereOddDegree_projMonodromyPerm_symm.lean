-- Prove2me | solution 1 for SphereOddDegree.projMonodromyPerm_symm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:57:17.859812+00:00
-- url     : https://prove2.me/submissions/1b550ecc-a5c1-47da-aa53-417d34074c3e

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy

set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) {x : RP n}
    (γ : Path.Homotopic.Quotient x x) :
    projMonodromyPerm n γ.symm = (projMonodromyPerm n γ)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← projMonodromyPerm_trans,
    Path.Homotopic.Quotient.trans_symm, projMonodromyPerm_refl]
end SphereOddDegree
