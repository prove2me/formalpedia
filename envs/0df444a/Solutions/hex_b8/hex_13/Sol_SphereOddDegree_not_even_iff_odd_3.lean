-- Prove2me | solution 3 for SphereOddDegree.not_even_iff_odd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:21.406639+00:00
-- url     : https://prove2.me/submissions/b5609f8c-fbbc-46e1-aafb-aa341dc6d6e0

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
theorem solution (z : ℤ) : ¬ Even z ↔ Odd z := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold Even; try unfold Odd; first | tauto | simp_all | grind | aesop)
