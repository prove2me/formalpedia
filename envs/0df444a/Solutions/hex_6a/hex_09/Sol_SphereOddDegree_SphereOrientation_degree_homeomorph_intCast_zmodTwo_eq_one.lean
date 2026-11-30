-- Prove2me | solution 1 for SphereOddDegree.SphereOrientation.degree_homeomorph_intCast_zmodTwo_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:00:29.452342+00:00
-- url     : https://prove2.me/submissions/85bcf915-acc3-4ec2-a4d9-9ff424a4ceae

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Theorems.hex_c1.hex_7b.Thm_SphereOddDegree_degreeOfIso_homeomorph_intCast_zmodTwo_eq_one

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)
namespace SphereOddDegree.SphereOrientation
theorem _root_.solution {n : ℕ}
    (h : Sphere n ≃ₜ Sphere n) :
    ((o.degree (h : C(Sphere n, Sphere n)) : ZMod 2)) = 1 :=
  degreeOfIso_homeomorph_intCast_zmodTwo_eq_one (o.iso n) h
end SphereOddDegree.SphereOrientation
