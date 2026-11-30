-- Prove2me | solution 1 for SphereOddDegree.degreeOfIso_comp_intCast_zmodTwo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:03:49.001987+00:00
-- url     : https://prove2.me/submissions/e046dfde-5024-4297-83ef-78cf5a1f62b4

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Theorems.hex_cd.hex_49.Thm_SphereOddDegree_intCast_zmodTwo_mul
import Theorems.hex_96.hex_8f.Thm_SphereOddDegree_degreeOfIso_comp


set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ}
    (e : SphereTopHomologyIso n) (f g : C(Sphere n, Sphere n)) :
    ((degreeOfIso e (g.comp f) : ZMod 2))
      = (degreeOfIso e g : ZMod 2) * (degreeOfIso e f : ZMod 2) := by
  rw [degreeOfIso_comp, intCast_zmodTwo_mul]
end SphereOddDegree
