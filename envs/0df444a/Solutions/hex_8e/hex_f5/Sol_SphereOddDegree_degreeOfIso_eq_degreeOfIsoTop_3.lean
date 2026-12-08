-- Prove2me | solution 3 for SphereOddDegree.degreeOfIso_eq_degreeOfIsoTop
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:57:34.145981+00:00
-- url     : https://prove2.me/submissions/e8d60695-f012-4e61-9ac9-68846b938412

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
set_option autoImplicit true
noncomputable section
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree
theorem solution {n : ℕ} (e : SphereTopHomologyIso n)
    (f : C(Sphere n, Sphere n)) :
    degreeOfIso e f = degreeOfIsoTop e (toTopCatSphereSelfMap f) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold degreeOfIso; try unfold degreeOfIsoTop; try unfold toTopCatSphereSelfMap; first | rfl | omega | ring | norm_num | simp_all | grind)
