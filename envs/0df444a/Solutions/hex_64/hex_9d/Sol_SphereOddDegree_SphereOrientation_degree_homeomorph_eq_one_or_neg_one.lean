-- Prove2me | solution 1 for SphereOddDegree.SphereOrientation.degree_homeomorph_eq_one_or_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:24:07.983518+00:00
-- url     : https://prove2.me/submissions/eca2c1f5-f611-4906-a88e-37ed4bf229ac

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
import Theorems.hex_cb.hex_46.Thm_SphereOddDegree_degreeOfIso_homeomorph_eq_one_or_neg_one

set_option autoImplicit true
noncomputable section
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)
namespace SphereOddDegree.SphereOrientation
theorem _root_.solution {n : ℕ} (h : Sphere n ≃ₜ Sphere n) :
    o.degree (h : C(Sphere n, Sphere n)) = 1
      ∨ o.degree (h : C(Sphere n, Sphere n)) = -1 :=
  degreeOfIso_homeomorph_eq_one_or_neg_one (o.iso n) h
end SphereOddDegree.SphereOrientation
