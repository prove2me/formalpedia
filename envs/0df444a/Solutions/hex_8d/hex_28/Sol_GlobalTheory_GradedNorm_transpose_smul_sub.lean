-- Prove2me | solution 1 for GlobalTheory.GradedNorm.transpose_smul_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T20:34:43.367566+00:00
-- url     : https://prove2.me/submissions/43c9962f-0972-4142-8af5-79f79895c997

import Mathlib
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_96.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparableHermitianFormsDetBounds
import Definitions.hex_b7.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvexCombinationMetricSandwich
import Definitions.hex_d4.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedFormComparisonPosSemidef

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GradedNorm
open Matrix GlobalTheory.LieMet
namespace GlobalTheory.GradedNorm
theorem _root_.solution {n : ℕ} (a : ℂ) (X Y : Matrix (Fin n) (Fin n) ℂ) : (a • X - Y)ᵀ = a • Xᵀ - Yᵀ := by
  rw [transpose_sub, transpose_smul]
end GlobalTheory.GradedNorm
