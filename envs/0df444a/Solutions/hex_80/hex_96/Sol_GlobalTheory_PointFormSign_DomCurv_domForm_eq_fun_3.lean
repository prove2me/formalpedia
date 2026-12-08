-- Prove2me | solution 3 for GlobalTheory.PointFormSign.DomCurv.domForm_eq_fun
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:42:34.802346+00:00
-- url     : https://prove2.me/submissions/aa8f3c89-d1be-45d2-8add-f4acca8c79c2

import Mathlib
import Definitions.hex_8c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegSqZero
import Definitions.hex_c1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegHermitianSquareCurvatureBoundedDomainHodgeG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MvPolynomial GlobalTheory.GoodMetric GlobalTheory.HermFrame GlobalTheory.PointFormSign
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ComplexOrder Topology
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PointFormSign GlobalTheory.PointFormSign.DomCurv
variable {m r : ℕ}
theorem solution : domForm m r = fun y => 1 + -(Matrix.of y * (Matrix.of y)ᴴ) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold domForm; try unfold Matrix.of; first | rfl | ring | abel | norm_num | simp_all | grind)
