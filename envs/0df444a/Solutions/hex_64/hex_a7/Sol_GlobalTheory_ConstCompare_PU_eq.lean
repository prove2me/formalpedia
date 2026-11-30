-- Prove2me | solution 1 for GlobalTheory.ConstCompare.PU_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:39:40.351295+00:00
-- url     : https://prove2.me/submissions/54a2f5e9-3fcf-4493-a06c-266c0bd58b31

import Mathlib
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DimensionConstantBounds
import Definitions.hex_1c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR
import Theorems.hex_18.hex_b4.Thm_GlobalTheory_ConstCompare_lrd_eq
import Theorems.hex_b5.hex_8c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DimensionConstantBounds_lrd_eq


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
theorem _root_.solution (D : D7) : WeightAlgebra.PU D = DimensionConstantBounds.PU D := by
  unfold WeightAlgebra.PU DimensionConstantBounds.PU DimensionConstantBounds.PUn; rw [lrd_eq]
end GlobalTheory.ConstCompare
