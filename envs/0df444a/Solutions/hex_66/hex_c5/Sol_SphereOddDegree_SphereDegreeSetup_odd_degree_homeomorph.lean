-- Prove2me | solution 1 for SphereOddDegree.SphereDegreeSetup.odd_degree_homeomorph
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:08:01.259128+00:00
-- url     : https://prove2.me/submissions/6c568eca-5363-43fe-9ce0-7f2decc040f9

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Theorems.hex_ed.hex_18.Thm_SphereOddDegree_odd_degreeOfIso_homeomorph


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereDegreeSetup
variable (S : SphereDegreeSetup)
namespace SphereOddDegree.SphereDegreeSetup
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) (h : Sphere n ≃ₜ Sphere n) :
    Odd (S.degree hn (h : C(Sphere n, Sphere n))) :=
  odd_degreeOfIso_homeomorph (S.orientation.iso n hn) h
end SphereOddDegree.SphereDegreeSetup
