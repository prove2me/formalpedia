-- Prove2me | solution 1 for SphereOddDegree.SphereDegreeSetup.degree_intCast_zmodTwo_eq_one_iff_odd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:10:24.403411+00:00
-- url     : https://prove2.me/submissions/641b587a-d588-43fe-bd4e-5b69dc310cac

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Theorems.hex_b5.hex_71.Thm_SphereOddDegree_degreeOfIso_intCast_zmodTwo_eq_one_iff_odd


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereDegreeSetup
variable (S : SphereDegreeSetup)
namespace SphereOddDegree.SphereDegreeSetup
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n)
    (f : C(Sphere n, Sphere n)) :
    ((S.degree hn f : ZMod 2) = 1) ↔ Odd (S.degree hn f) :=
  degreeOfIso_intCast_zmodTwo_eq_one_iff_odd (S.orientation.iso n hn) f
end SphereOddDegree.SphereDegreeSetup
