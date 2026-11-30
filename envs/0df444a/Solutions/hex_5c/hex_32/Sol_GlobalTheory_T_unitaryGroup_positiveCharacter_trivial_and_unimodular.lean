-- Prove2me | solution 1 for GlobalTheory.T.unitaryGroup_positiveCharacter_trivial_and_unimodular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:11:35.652206+00:00
-- url     : https://prove2.me/submissions/36734192-9422-4c84-93d4-d6a3804c9122

import Mathlib
import Definitions.hex_69.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryGroupPositiveCharacterTrivialAndUnimodula
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_c6.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryGroupPositiveCharacterTrivialAndUnimodulaStatement
import Theorems.hex_4b.hex_4c.Thm_GlobalTheory_JR_UnitChar_posChar_trivial_and_unimodular


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [NontriviallyNormedField F] [NontriviallyNormedField E] [NormedAlgebra F E] [StarRing E] [Unram F E] (r : ℕ), (∀ ch : Matrix.unitaryGroup (Fin r) E →* ℝ, Continuous ch → (∀ g, 0 < ch g) → ∀ g, ch g = 1) ∧ ∀ M : Meas r F E, (letI := M.mU; M.μU.IsMulRightInvariant) := by
  first | exact @GlobalTheory.JR.UnitChar.posChar_trivial_and_unimodular | exact GlobalTheory.JR.UnitChar.posChar_trivial_and_unimodular | (intros; apply GlobalTheory.JR.UnitChar.posChar_trivial_and_unimodular <;> assumption)
end _root_.GlobalTheory.T
