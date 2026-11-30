-- Prove2me | solution 1 for SphereOddDegree.SphereDegreeSetup.degreeTopCat_homotopy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:42:30.010613+00:00
-- url     : https://prove2.me/submissions/45418afe-dec1-41f9-9fae-be3b46ffec15

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Theorems.hex_c6.hex_07.Thm_SphereOddDegree_degreeOfIsoTop_eq_of_homotopic


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereDegreeSetup
variable (S : SphereDegreeSetup)
namespace SphereOddDegree.SphereDegreeSetup
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n)
    {g h : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n}
    (H : ContinuousMap.Homotopic g.hom h.hom) :
    S.degreeTopCat hn g = S.degreeTopCat hn h :=
  degreeOfIsoTop_eq_of_homotopic S.prism (S.orientation.iso n hn) H
end SphereOddDegree.SphereDegreeSetup
