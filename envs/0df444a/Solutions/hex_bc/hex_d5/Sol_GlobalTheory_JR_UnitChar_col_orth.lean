-- Prove2me | solution 1 for GlobalTheory.JR.UnitChar.col_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:00:48.154169+00:00
-- url     : https://prove2.me/submissions/99b5cd11-7ed9-406a-b4d5-95f48cc6a1c8

import Mathlib
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjTransposeVecMulVecSelf
import Definitions.hex_81.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCompactIntMatrix
import Definitions.hex_69.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryGroupPositiveCharacterTrivialAndUnimodula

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
theorem _root_.solution (g : unitaryGroup (Fin r) E) (i k : Fin r) :
    star (col (g : Matrix (Fin r) (Fin r) E) i) ⬝ᵥ col (g : Matrix (Fin r) (Fin r) E) k =
      (1 : Matrix (Fin r) (Fin r) E) i k := by
  have h := congrFun (congrFun (mem_unitaryGroup_iff'.1 g.2) i) k
  rw [← h]
  simp [Matrix.mul_apply, dotProduct, col, Matrix.star_apply]
end GlobalTheory.JR.UnitChar
