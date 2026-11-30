-- Prove2me | solution 1 for GlobalTheory.EichlerChangeGL.denom_toGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:26:08.142073+00:00
-- url     : https://prove2.me/submissions/568e18ef-2e8f-4d25-b049-a87a0b1bfce7

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_07.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralFromISlashChangeOfVariables
import Definitions.hex_7c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralChangeOfVariablesIntMatrixSlash
import Theorems.hex_cf.hex_2f.Thm_GlobalTheory_EichlerChangeGL_toGL_entry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
noncomputable section
open GlobalTheory GlobalTheory.EichlerChangeGL
open GlobalTheory.EichlerChange
namespace GlobalTheory.EichlerChangeGL
theorem _root_.solution (g : Matrix (Fin 2) (Fin 2) ℤ) (h : g.det ≠ 0) (z : ℂ) :
    denom (toGL g) z = ((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ) := by
  rw [denom, toGL_entry g h, toGL_entry g h]
  simp
end GlobalTheory.EichlerChangeGL
