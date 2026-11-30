-- Prove2me | solution 1 for SphereOddDegree.degreeOfIso_intCast_zmodTwo_eq_one_iff_odd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:47:56.604307+00:00
-- url     : https://prove2.me/submissions/ace38007-9dee-4fdf-a4ea-c534b05851f1

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Theorems.hex_7b.hex_1c.Thm_SphereOddDegree_intCast_zmodTwo_eq_one_iff_odd

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ}
    (e : SphereTopHomologyIso n) (f : C(Sphere n, Sphere n)) :
    ((degreeOfIso e f : ZMod 2) = 1) ↔ Odd (degreeOfIso e f) :=
  intCast_zmodTwo_eq_one_iff_odd _
end SphereOddDegree
