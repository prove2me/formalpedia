-- Prove2me | solution 1 for GlobalTheory.T.matrix_completion_first_column
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:39:23.752564+00:00
-- url     : https://prove2.me/submissions/93a2751f-7aec-434d-862a-d25c0c122193

import Mathlib
import Definitions.hex_f1.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixCompletionFirstColumn
import Mathlib
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_31.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixCompletionFirstColumnStatement
import Theorems.hex_52.hex_de.Thm_GlobalTheory_frame_first_column_first_row


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (m : ℕ) (v φ : Fin (m + 1) → ℂ), φ ⬝ᵥ v = 1 → ∃ P P' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ, P * P' = 1 ∧ (∀ i, P i 0 = v i) ∧ ∀ j, P' 0 j = φ j := by
  first | exact @GlobalTheory.frame_first_column_first_row | exact GlobalTheory.frame_first_column_first_row | (intros; apply GlobalTheory.frame_first_column_first_row <;> assumption)
end _root_.GlobalTheory.T
