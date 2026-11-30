-- Prove2me | solution 1 for SphereOddDegree.not_homotopic_of_degreeOfIsoTop_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:21:51.950617+00:00
-- url     : https://prove2.me/submissions/2d90e5fa-4a88-4178-89b7-9c12cdbafda7

import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
import Theorems.hex_c6.hex_07.Thm_SphereOddDegree_degreeOfIsoTop_eq_of_homotopic

set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (prism : SingularPrismOperator) {n : ℕ}
    (e : SphereTopHomologyIso n)
    {g h : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n}
    (hne : degreeOfIsoTop e g ≠ degreeOfIsoTop e h) :
    ¬ ContinuousMap.Homotopic g.hom h.hom :=
  fun hh => hne (degreeOfIsoTop_eq_of_homotopic prism e hh)
end SphereOddDegree
