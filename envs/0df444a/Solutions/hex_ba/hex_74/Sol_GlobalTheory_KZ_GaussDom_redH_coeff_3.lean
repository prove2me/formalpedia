-- Prove2me | solution 3 for GlobalTheory.KZ.GaussDom.redH_coeff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:36:34.51936+00:00
-- url     : https://prove2.me/submissions/c84d85e8-21ee-4d5f-883f-3a1f6aa9d2d6

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_e6.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_NormOrderPfA
import Definitions.hex_30.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsValuationSubringGaussModularFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.GaussDom
variable {Ω : Type} [Field Ω] (V : ValuationSubring Ω)
theorem solution (x : HahnSeries ℚ V) (r : ℚ) :
    (redH V x).coeff r = IsLocalRing.residue V (x.coeff r) := by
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
  | (try unfold redH; try unfold coeff; try unfold IsLocalRing.residue; first | rfl | ring | abel | norm_num | simp_all | grind)
