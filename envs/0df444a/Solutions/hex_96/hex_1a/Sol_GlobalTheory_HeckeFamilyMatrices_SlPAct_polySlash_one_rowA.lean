-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.SlPAct.polySlash_one_rowA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:33:12.262435+00:00
-- url     : https://prove2.me/submissions/f2272b4f-3c33-4e29-baff-c45b91f0a88c

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PolyDegreeSlashActionRightActionProperties
import Theorems.hex_7d.hex_e3.Thm_GlobalTheory_HeckeFamilyMatrices_SlPAct_polySlash_one_linear

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Matrix
open scoped MatrixGroups
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.SlPAct
namespace GlobalTheory.HeckeFamilyMatrices.SlPAct
theorem _root_.solution (g h : Matrix (Fin 2) (Fin 2) ℤ) : slP 1 h (rowA g) = rowA (g * h) := by
  rw [rowA, polySlash_one_linear]
  simp only [rowA, rowB, Matrix.mul_apply, Fin.sum_univ_two]
  push_cast
  simp only [C_add, C_mul]
  ring
end GlobalTheory.HeckeFamilyMatrices.SlPAct
