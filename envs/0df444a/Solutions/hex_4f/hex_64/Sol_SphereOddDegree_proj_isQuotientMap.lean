-- Prove2me | solution 1 for SphereOddDegree.proj_isQuotientMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:42:33.449125+00:00
-- url     : https://prove2.me/submissions/37060970-93d1-45b7-b35b-093be14d9d15

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) :
    Topology.IsQuotientMap (proj n : Sphere n → RP n) := by
  exact isQuotientMap_quotient_mk'
end SphereOddDegree
