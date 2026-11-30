-- Prove2me | solution 1 for SphereOddDegree.SphereDegreeSetup.degree_homeomorph_eq_one_or_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:07:58.289581+00:00
-- url     : https://prove2.me/submissions/dc70bc02-5e92-4ba5-b4a2-cb9e04bd169b

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Theorems.hex_cb.hex_46.Thm_SphereOddDegree_degreeOfIso_homeomorph_eq_one_or_neg_one


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereDegreeSetup
variable (S : SphereDegreeSetup)
namespace SphereOddDegree.SphereDegreeSetup
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n)
    (h : Sphere n ≃ₜ Sphere n) :
    S.degree hn (h : C(Sphere n, Sphere n)) = 1
      ∨ S.degree hn (h : C(Sphere n, Sphere n)) = -1 :=
  degreeOfIso_homeomorph_eq_one_or_neg_one (S.orientation.iso n hn) h
end SphereOddDegree.SphereDegreeSetup
