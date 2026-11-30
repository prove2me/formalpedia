-- Prove2me | solution 1 for GlobalTheory.JR.UnitChar.posChar_trivial_and_unimodular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:01:49.815533+00:00
-- url     : https://prove2.me/submissions/9a273e90-d00e-4992-9ed0-e9ade0f7c232

import Mathlib
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjTransposeVecMulVecSelf
import Definitions.hex_81.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCompactIntMatrix
import Definitions.hex_69.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryGroupPositiveCharacterTrivialAndUnimodula
import Theorems.hex_43.hex_03.Thm_GlobalTheory_JR_UnitChar_char_eq_one
import Theorems.hex_4c.hex_21.Thm_GlobalTheory_JR_UnitChar_isMulRightInvariant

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
namespace GlobalTheory.JR.UnitChar
theorem _root_.solution : ∀ (F E : Type) [NontriviallyNormedField F] [NontriviallyNormedField E]
    [NormedAlgebra F E] [StarRing E] [Unram F E] (r : ℕ),
    (∀ ch : Matrix.unitaryGroup (Fin r) E →* ℝ, Continuous ch → (∀ g, 0 < ch g) → ∀ g, ch g = 1) ∧
      ∀ M : Meas r F E, (letI := M.mU; M.μU.IsMulRightInvariant) := by
  intro F E _ _ _ _ _ r
  exact ⟨fun ch hc hpos g => char_eq_one (F := F) r ch hc hpos g, fun M => isMulRightInvariant r M⟩
end GlobalTheory.JR.UnitChar
