-- Prove2me | solution 2 for SphereOddDegree.SphereDegreeSetup.degree_eq_degreeOfIso
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:18:16.731901+00:00
-- url     : https://prove2.me/submissions/01756df3-33b9-475e-a53b-d267230d5525

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereDegreeSetup
variable (S : SphereDegreeSetup)
theorem solution {n : ℕ} (hn : 1 ≤ n) (f : C(Sphere n, Sphere n)) :
    S.degree hn f = degreeOfIso (S.orientation.iso n hn) f := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
