-- Prove2me | solution 1 for SphereOddDegree.proj_fiber_finite
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:53:05.522457+00:00
-- url     : https://prove2.me/submissions/99b49abf-e9c3-4708-b88b-624161615996

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Theorems.hex_70.hex_e9.Thm_SphereOddDegree_proj_fiber_encard_eq_two

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (q : RP n) :
    (proj n ⁻¹' {q}).Finite :=
  Set.finite_of_encard_eq_coe (by rw [proj_fiber_encard_eq_two]; rfl)
end SphereOddDegree
