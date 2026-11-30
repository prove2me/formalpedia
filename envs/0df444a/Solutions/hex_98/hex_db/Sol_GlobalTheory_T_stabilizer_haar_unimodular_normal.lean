-- Prove2me | solution 1 for GlobalTheory.T.stabilizer_haar_unimodular_normal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:06:55.834685+00:00
-- url     : https://prove2.me/submissions/f26b06a3-0233-4982-9890-cc18b1891dad

import Mathlib
import Definitions.hex_e4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormal
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_76.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormalStatement
import Theorems.hex_c4.hex_e0.Thm_GlobalTheory_Amp_StabHaar_lebesgue_haar_unimodular_stabilizer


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
theorem _root_.solution : ∀ (k r j : ℕ) (hj : j ≤ r) (z z' : (Fin (2 * r + k + 1) → ℂ)), ∀ (g₀ : Mat k r) (β : Fin r → ℕ) (c : ℂ), inWb k r z → inWb k r z' → 0 < Tz k r z → IsNormal0 k r hj β c z z' g₀ → IsHaarOn (Rset k r g₀) (lebR0 k r j β) ∧ IsUnimod (Rset k r g₀) (lebR0 k r j β) := by
  first | exact @GlobalTheory.Amp.StabHaar.lebesgue_haar_unimodular_stabilizer | exact GlobalTheory.Amp.StabHaar.lebesgue_haar_unimodular_stabilizer | (intros; apply GlobalTheory.Amp.StabHaar.lebesgue_haar_unimodular_stabilizer <;> assumption)
end _root_.GlobalTheory.T
