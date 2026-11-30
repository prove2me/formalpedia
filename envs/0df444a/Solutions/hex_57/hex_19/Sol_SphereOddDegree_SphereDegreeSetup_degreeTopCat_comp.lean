-- Prove2me | solution 1 for SphereOddDegree.SphereDegreeSetup.degreeTopCat_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:25:28.186684+00:00
-- url     : https://prove2.me/submissions/0eed83f1-a52a-44d3-b3ba-1de3e69c520a

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Theorems.hex_2d.hex_35.Thm_SphereOddDegree_degreeOfIsoTop_comp


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereDegreeSetup
variable (S : SphereDegreeSetup)
namespace SphereOddDegree.SphereDegreeSetup
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n)
    (g h : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n) :
    S.degreeTopCat hn (g ≫ h) = S.degreeTopCat hn h * S.degreeTopCat hn g :=
  degreeOfIsoTop_comp (S.orientation.iso n hn) g h
end SphereOddDegree.SphereDegreeSetup
