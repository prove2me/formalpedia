-- Prove2me | solution 1 for GlobalTheory.ConstCompare.weight_constant_eq_dimension_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:54:05.863449+00:00
-- url     : https://prove2.me/submissions/2dc9e70d-9abe-4d9a-bffe-433125db2fa8

import Mathlib
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DimensionConstantBounds
import Definitions.hex_1c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR
import Theorems.hex_cc.hex_a4.Thm_GlobalTheory_ConstCompare_dimY_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstCompare
open Formalism.BasicNotions Formalism.MainNotions NumberField
open GlobalTheory.IndefiniteRowSideFullHecke
variable {D : D7}
namespace GlobalTheory.ConstCompare
theorem _root_.solution (D : D7) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) : WeightAlgebra.DivisibilityWeightConstant D j = DimensionConstantBounds.DivisibilityWeightConstant D := by
  unfold WeightAlgebra.DivisibilityWeightConstant DimensionConstantBounds.DivisibilityWeightConstant DimensionConstantBounds.r1; rw [dimY_eq D h1 h2]; push_cast; rfl
end GlobalTheory.ConstCompare
