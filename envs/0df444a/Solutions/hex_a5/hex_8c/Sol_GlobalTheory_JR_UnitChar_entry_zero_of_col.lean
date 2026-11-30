-- Prove2me | solution 1 for GlobalTheory.JR.UnitChar.entry_zero_of_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:52:25.235833+00:00
-- url     : https://prove2.me/submissions/71816044-31c6-41c6-a7e5-3b4dd8d1cc16

import Mathlib
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjTransposeVecMulVecSelf
import Definitions.hex_81.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCompactIntMatrix
import Definitions.hex_69.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryGroupPositiveCharacterTrivialAndUnimodula
import Theorems.hex_bc.hex_d5.Thm_GlobalTheory_JR_UnitChar_col_orth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.UnitChar
variable {r : ℕ} {E : Type} [NontriviallyNormedField E] [StarRing E]
namespace GlobalTheory.JR.UnitChar
theorem _root_.solution (g : unitaryGroup (Fin r) E) {i k : Fin r} (hik : i ≠ k)
    (hi : col (g : Matrix (Fin r) (Fin r) E) i = Pi.single i 1) : (g : Matrix (Fin r) (Fin r) E) i k = 0 := by
  have h := col_orth g i k
  rw [hi, Matrix.one_apply_ne hik] at h
  simpa [col] using h
end GlobalTheory.JR.UnitChar
