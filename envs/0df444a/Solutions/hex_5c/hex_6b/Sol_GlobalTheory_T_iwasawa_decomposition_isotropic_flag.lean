-- Prove2me | solution 1 for GlobalTheory.T.iwasawa_decomposition_isotropic_flag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:57:11.446999+00:00
-- url     : https://prove2.me/submissions/a5d0a3df-ed96-49a0-960b-e9f0987b9623

import Mathlib
import Definitions.hex_e6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionIsotropicFlag
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_a5.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionIsotropicFlagStatement
import Theorems.hex_27.hex_f6.Thm_GlobalTheory_Amp_Iwa_iwasawa


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k r : ℕ), ∀ g ∈ GG k r, ∃ n ∈ Nset k r, ∃ a : Fin r → ℝ, (∀ b, 0 < a b) ∧ ∃ m ∈ UH (Hb k), ∃ κ ∈ (GG k r ∩ (Matrix.unitaryGroup (Fin (2 * r + k + 1)) ℂ : Set (Mat k r))), g = n * uEmb k r (Matrix.diagonal fun b => (a b : ℂ)) * mEmb k r m * κ := by
  first | exact @GlobalTheory.Amp.Iwa.iwasawa | exact GlobalTheory.Amp.Iwa.iwasawa | (intros; apply GlobalTheory.Amp.Iwa.iwasawa <;> assumption)
end _root_.GlobalTheory.T
