-- Prove2me | solution 1 for SphereOddDegree.proj_surjective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:46:23.901872+00:00
-- url     : https://prove2.me/submissions/a0433714-fce4-4706-899c-3ae1227a36a7

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Theorems.hex_51.hex_ff.Thm_SphereOddDegree_RP_exists_rep

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) :
    Function.Surjective (proj n) :=
  RP.exists_rep
end SphereOddDegree
