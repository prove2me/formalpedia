-- Prove2me | solution 1 for GlobalTheory.T.twoFlagsGramNumber_mul_topMinorNorm_le_two_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:16:55.470955+00:00
-- url     : https://prove2.me/submissions/d308efb8-b145-47c6-a70e-a7569daeda9b

import Mathlib
import Definitions.hex_cd.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoFlagsGramNumberMulTopMinorNormLeTwoPow
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_8a.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoFlagsGramNumberMulTopMinorNormLeTwoPowStatement
import Theorems.hex_1e.hex_0b.Thm_GlobalTheory_Amp_LemA_Yv_mul_Yv_mul_Dr_le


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
theorem _root_.solution : ∀ (k r : ℕ) (z z' : (Fin (2 * r + k + 1) → ℂ)) (γ : Mat k r), TwoFl k r z z' γ → ∀ x ∈ GG k r, Yv k r z z' γ x * Yv k r z' z γ⁻¹ (γ * x) * Dr k r z z' γ ≤ 2 ^ r := by
  first | exact @GlobalTheory.Amp.LemA.Yv_mul_Yv_mul_Dr_le | exact GlobalTheory.Amp.LemA.Yv_mul_Yv_mul_Dr_le | (intros; apply GlobalTheory.Amp.LemA.Yv_mul_Yv_mul_Dr_le <;> assumption)
end _root_.GlobalTheory.T
