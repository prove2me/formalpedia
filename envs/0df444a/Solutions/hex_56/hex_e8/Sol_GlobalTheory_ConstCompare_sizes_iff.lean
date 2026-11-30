-- Prove2me | solution 1 for GlobalTheory.ConstCompare.sizes_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:04:11.574225+00:00
-- url     : https://prove2.me/submissions/8d9183d3-9a24-4dd2-b301-6ad3e283da97

import Mathlib
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DimensionConstantBounds
import Definitions.hex_1c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR
import Theorems.hex_25.hex_a3.Thm_GlobalTheory_ConstCompare_x_le_of_sq_le_f_mul_r
import Theorems.hex_5e.hex_4c.Thm_GlobalTheory_ConstCompare_row_rd
import Theorems.hex_d3.hex_fa.Thm_GlobalTheory_ConstCompare_log_abs_discr_le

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
theorem _root_.solution (L : SizeData₂ D) (C : ℝ) :
    (WeightAlgebra.ParA L C ∧ RowsSecond L) ↔ (DimensionConstantBounds.Sizes L C ∧ RowsFirst L C) := by
  constructor
  · rintro ⟨⟨-, a2, -, a4, a5, a6, a7, a8, a9, -⟩, b1, b2, b3⟩
    exact ⟨⟨b1, b2, a4, a5, a7, ⟨a8, a9⟩, b3⟩, a2, a6⟩
  · rintro ⟨⟨b1, b2, a4, a5, a7, ⟨a8, a9⟩, b3⟩, a2, a6⟩
    have hC : 1 ≤ C := by
      have h := (x_le_of_sq_le_f_mul_r L b1).trans a2
      rw [← Real.rpow_le_rpow_left_iff L.sc.one_lt_alt, Real.rpow_one]; exact h
    exact ⟨⟨x_le_of_sq_le_f_mul_r L b1, a2, log_abs_discr_le L hC b2, a4, a5, a6, a7, a8, a9, row_rd D b3⟩, b1, b2, b3⟩
end GlobalTheory.ConstCompare
