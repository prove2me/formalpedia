-- Prove2me | solution 1 for SphereOddDegree.degreeOfIso_const
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:30:48.671902+00:00
-- url     : https://prove2.me/submissions/d14b0e21-0a36-48d3-8a8d-34a9e3afa1b4

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
import Theorems.hex_11.hex_43.Thm_SphereOddDegree_inducedOnTopHomology_const

set_option autoImplicit true
noncomputable section
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (e : SphereTopHomologyIso n) (hn : n ≠ 0)
    (c : Sphere n) :
    degreeOfIso e (ContinuousMap.const (Sphere n) c) = 0 := by
  rw [degreeOfIso, inducedOnTopHomology_const hn c, map_zero]
end SphereOddDegree
