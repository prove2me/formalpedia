-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KLI.mob_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:14:56.884082+00:00
-- url     : https://prove2.me/submissions/82a126d8-47e9-4657-9465-bf3e4539962e

import Definitions.hex_d2.hex_86.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_ContinuousWeightFactorUnitary
import Definitions.hex_fc.hex_bc.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_MobJJDiag
import Theorems.hex_a2.hex_6a.Thm_P2M_PositivityTheory_SiegelWeilFormula_KLI_toBlocks___mul_7c4789529f79
import Theorems.hex_db.hex_f5.Thm_P2M_PositivityTheory_SiegelWeilFormula_KLI_toBlocks___mul_eaf5b0f26355
import Theorems.hex_36.hex_8e.Thm_P2M_PositivityTheory_SiegelWeilFormula_KLI_toBlocks___mul_67ec974610fe
import Theorems.hex_81.hex_04.Thm_P2M_PositivityTheory_SiegelWeilFormula_KLI_toBlocks___mul_97882805098b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open MeasureTheory PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KLI
variable {m n : ℕ}
namespace PositivityTheory.SiegelWeilFormula.KLI
theorem _root_.solution (M N : M2 n) (Z : Matrix (Fin n) (Fin n) ℂ) (hV : IsUnit (N.toBlocks₂₁ * Z + N.toBlocks₂₂).det) :
    mob (M * N) Z = mob M (mob N Z) := by
  set V := N.toBlocks₂₁ * Z + N.toBlocks₂₂ with hVdef
  set W := N.toBlocks₁₁ * Z + N.toBlocks₁₂ with hWdef
  have h1 : (M * N).toBlocks₁₁ * Z + (M * N).toBlocks₁₂ = M.toBlocks₁₁ * W + M.toBlocks₁₂ * V := by
    rw [toBlocks₁₁_mul, toBlocks₁₂_mul, hVdef, hWdef]; noncomm_ring
  have h2 : (M * N).toBlocks₂₁ * Z + (M * N).toBlocks₂₂ = M.toBlocks₂₁ * W + M.toBlocks₂₂ * V := by
    rw [toBlocks₂₁_mul, toBlocks₂₂_mul, hVdef, hWdef]; noncomm_ring
  clear_value V W
  have hVV : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V hV
  have hVV' : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hV
  have e1 : M.toBlocks₁₁ * (W * V⁻¹) + M.toBlocks₁₂ = (M.toBlocks₁₁ * W + M.toBlocks₁₂ * V) * V⁻¹ := by
    rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hVV, Matrix.mul_one]
  have e2 : M.toBlocks₂₁ * (W * V⁻¹) + M.toBlocks₂₂ = (M.toBlocks₂₁ * W + M.toBlocks₂₂ * V) * V⁻¹ := by
    rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hVV, Matrix.mul_one]
  unfold mob
  rw [h1, h2, ← hWdef, ← hVdef, e1, e2, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv V hV, Matrix.mul_assoc,
    ← Matrix.mul_assoc V⁻¹, hVV', Matrix.one_mul]
end PositivityTheory.SiegelWeilFormula.KLI
