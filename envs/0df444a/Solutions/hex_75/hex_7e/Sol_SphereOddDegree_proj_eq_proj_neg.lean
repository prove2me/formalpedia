-- Prove2me | solution 1 for SphereOddDegree.proj_eq_proj_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:45:52.789658+00:00
-- url     : https://prove2.me/submissions/606f71ed-0cbb-45a8-b867-76e6f257ec3f

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Theorems.hex_27.hex_15.Thm_SphereOddDegree_proj_neg

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (x : Sphere n) :
    proj n x = proj n (-x) := by
  exact (proj_neg x).symm
end SphereOddDegree
