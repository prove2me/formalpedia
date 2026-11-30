-- Prove2me | solution 1 for SphereOddDegree.SphereOrientation.degree_comp_intCast_zmodTwo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:59:58.646745+00:00
-- url     : https://prove2.me/submissions/0ec944d6-15d0-4067-8fd4-8cfc15ceeb15

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Theorems.hex_a4.hex_98.Thm_SphereOddDegree_degreeOfIso_comp_intCast_zmodTwo

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)
namespace SphereOddDegree.SphereOrientation
theorem _root_.solution {n : ℕ} (f g : C(Sphere n, Sphere n)) :
    ((o.degree (g.comp f) : ZMod 2))
      = (o.degree g : ZMod 2) * (o.degree f : ZMod 2) :=
  degreeOfIso_comp_intCast_zmodTwo (o.iso n) f g
end SphereOddDegree.SphereOrientation
