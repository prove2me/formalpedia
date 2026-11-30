-- Prove2me | solution 1 for SphereOddDegree.mem_proj_fiber
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:44:13.377103+00:00
-- url     : https://prove2.me/submissions/dc3f6766-8667-49a6-b7aa-befba830a33e

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Theorems.hex_4f.hex_a4.Thm_SphereOddDegree_proj_eq_iff

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} {x y : Sphere n} :
    y ∈ proj n ⁻¹' {proj n x} ↔ y = x ∨ y = -x := by
  rw [Set.mem_preimage, Set.mem_singleton_iff]
  exact proj_eq_iff
end SphereOddDegree
