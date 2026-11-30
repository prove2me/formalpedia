-- Prove2me | solution 1 for GlobalTheory.ConstCompare.flipOneTwo_eq_sizeConstantAtWeight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:39:43.566418+00:00
-- url     : https://prove2.me/submissions/f42f904d-729f-4d8b-ad04-373bf453d368

import Mathlib
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DimensionConstantBounds
import Definitions.hex_1c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR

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
theorem _root_.solution (D : D7) (nW : ℕ) : WeightAlgebra.sizeConstantAtParamsWeight D nW = DimensionConstantBounds.sizeConstantAtWeight D nW := by
  have h : (WeightAlgebra.g0 D : ℝ) = 2 * (DimensionConstantBounds.r1 : ℝ) ^ 4 * (D.R.r : ℝ) := by
    unfold WeightAlgebra.g0 DimensionConstantBounds.r1; push_cast; ring
  unfold WeightAlgebra.sizeConstantAtParamsWeight DimensionConstantBounds.sizeConstantAtWeight; rw [h]
end GlobalTheory.ConstCompare
