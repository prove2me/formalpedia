-- Prove2me | solution 1 for SphereOddDegree.SphereOrientation.degree_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:59:56.632866+00:00
-- url     : https://prove2.me/submissions/eae6c417-884f-4b49-92ef-5f0c92753f73

import Definitions.hex_7e.hex_d2.Def_NRR_OddSphereDegree_AlgebraicTopology_Degree
import Definitions.hex_e8.hex_19.Def_NRR_OddSphereDegree_RPnLowDimensional
import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Theorems.hex_96.hex_8f.Thm_SphereOddDegree_degreeOfIso_comp


set_option autoImplicit true
open CategoryTheory AlgebraicTopology
noncomputable section
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)
namespace SphereOddDegree.SphereOrientation
theorem _root_.solution {n : ℕ} (f g : C(Sphere n, Sphere n)) :
    o.degree (g.comp f) = o.degree g * o.degree f :=
  degreeOfIso_comp (o.iso n) f g
end SphereOddDegree.SphereOrientation
