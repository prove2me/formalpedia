-- Prove2me | solution 1 for SphereOddDegree.proj_fiber_encard_eq_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:36:31.836125+00:00
-- url     : https://prove2.me/submissions/429b46af-4f00-4076-a50e-1835ad242487

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Theorems.hex_51.hex_ff.Thm_SphereOddDegree_RP_exists_rep
import Theorems.hex_20.hex_a6.Thm_SphereOddDegree_proj_fiber_encard

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (q : RP n) :
    (proj n ⁻¹' {q}).encard = 2 := by
  obtain ⟨x, rfl⟩ := RP.exists_rep q
  exact proj_fiber_encard x
end SphereOddDegree
