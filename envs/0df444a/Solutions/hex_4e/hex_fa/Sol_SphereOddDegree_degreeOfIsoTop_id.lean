-- Prove2me | solution 1 for SphereOddDegree.degreeOfIsoTop_id
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:19:23.757893+00:00
-- url     : https://prove2.me/submissions/8c9f140d-fdcd-45f5-8ffa-efda151becbc

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening

set_option autoImplicit true
noncomputable section
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (e : SphereTopHomologyIso n) :
    degreeOfIsoTop e (𝟙 (TopCat.sphere.{0} n)) = 1 := by
  rw [degreeOfIsoTop, (singularHomologyℤ n).map_id]
  exact map_one _
end SphereOddDegree
