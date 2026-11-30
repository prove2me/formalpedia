-- Prove2me | solution 1 for SphereOddDegree.proj_two_sheeted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:52:35.333076+00:00
-- url     : https://prove2.me/submissions/6853da63-d02c-4b98-ba94-3fda24866337

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Theorems.hex_d0.hex_39.Thm_SphereOddDegree_proj_fiber
import Theorems.hex_b8.hex_d8.Thm_SphereOddDegree_ne_neg_self


set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (x : Sphere n) :
    x ≠ -x ∧ proj n ⁻¹' {proj n x} = {x, -x} :=
  ⟨ne_neg_self x, proj_fiber x⟩
end SphereOddDegree
