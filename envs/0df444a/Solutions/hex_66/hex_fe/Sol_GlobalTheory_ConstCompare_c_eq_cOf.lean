-- Prove2me | solution 1 for GlobalTheory.ConstCompare.c_eq_cOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:57:48.848146+00:00
-- url     : https://prove2.me/submissions/30313a0c-5b2a-4abf-98b7-96bd5804b5cb

import Mathlib
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DimensionConstantBounds
import Definitions.hex_1c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR
import Theorems.hex_f0.hex_2d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DimensionConstantBounds_RR_eq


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
theorem _root_.solution (L : SizeData₂ D) {j : ℕ} (C A : ℝ) (w : WeightFamilies.Wt D j) :
    WeightAlgebra.cc D L C A 7 w = DimensionConstantBounds.cOf D (WeightFamilies.PPv D L C A) (DimensionConstantBounds.degF w) := by
  unfold WeightAlgebra.cc DimensionConstantBounds.cOf; rw [DimensionConstantBounds.RR_eq]; rfl
end GlobalTheory.ConstCompare
