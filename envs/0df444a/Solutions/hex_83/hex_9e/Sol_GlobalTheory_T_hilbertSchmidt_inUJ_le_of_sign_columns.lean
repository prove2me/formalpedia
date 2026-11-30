-- Prove2me | solution 1 for GlobalTheory.T.hilbertSchmidt_inUJ_le_of_sign_columns
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:40:46.880462+00:00
-- url     : https://prove2.me/submissions/00d45b00-be0b-47be-a136-c355e7f63c69

import Mathlib
import Definitions.hex_a2.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HilbertSchmidtInUJLeOfSignColumns
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_33.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HilbertSchmidtInUJLeOfSignColumnsStatement
import Theorems.hex_81.hex_81.Thm_GlobalTheory_hs_le_of_cols


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (s : Bool) (h : Matrix (Fin n) (Fin n) ℂ), inUJ ε h → hs h ≤ n + 4 * ∑ i, ∑ j ∈ univ.filter (fun j => ε j = s), ‖h i j‖ ^ 2 := by
  first | exact @GlobalTheory.hs_le_of_cols | exact GlobalTheory.hs_le_of_cols | (intros; apply GlobalTheory.hs_le_of_cols <;> assumption)
end _root_.GlobalTheory.T
