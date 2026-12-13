-- Prove2me | solution 2 for SphereOddDegree.degreeMonoidHomTop_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:02:55.647202+00:00
-- url     : https://prove2.me/submissions/0f2b7e80-dc7e-4cb6-b716-89ac7579f633

import Mathlib
import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
theorem solution {n : ℕ} (e : SphereTopHomologyIso n)
    (g : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n) :
    degreeMonoidHomTop e g = degreeOfIsoTop e g := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold degreeMonoidHomTop; try unfold degreeOfIsoTop; first | rfl | simp_all | ring | omega | grind | aesop)
