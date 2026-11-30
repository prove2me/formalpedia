-- Prove2me | solution 1 for GlobalTheory.T.flagGram_eq_gramDetProjection_normalForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:56:39.425466+00:00
-- url     : https://prove2.me/submissions/8ba5fa35-b4e6-4f2c-9951-c997411febfb

import Mathlib
import Definitions.hex_c7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagGramEqGramDetProjectionNormalForm
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_b3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagGramEqGramDetProjectionNormalFormStatement
import Theorems.hex_5c.hex_90.Thm_GlobalTheory_Amp_NormalGram_Yj_eq_gramProj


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
theorem _root_.solution : ∀ (k r j : ℕ) (hj : j ≤ r) (z z' : (Fin (2 * r + k + 1) → ℂ)), ∀ (g₀ : Mat k r) (β : Fin r → ℕ) (c : ℂ), inWb k r z → inWb k r z' → 0 < Tz k r z → IsNormal0 k r hj β c z z' g₀ → ∀ m ∈ UH (Hb k), ∃ P₀ : Submodule ℂ (EuclideanSpace ℂ (Fin (k + 1))), k - 1 ≤ Module.finrank ℂ P₀ ∧ ∀ (q : PSec k r j × (UToff β → ℂ)) (a : Fin r → ℝ), (∀ b, 0 < a b) → Yj k r hj z z' g₀ (sEl k r j β q * (uEmb k r (Matrix.diagonal fun b => (a b : ℂ)) * mEmb k r m)) = gramProj P₀ fun b : Fin j => m⁻¹ *ᵥ q.1.1 ⟨Fin.castLE hj b, b.2⟩ := by
  first | exact @GlobalTheory.Amp.NormalGram.Yj_eq_gramProj | exact GlobalTheory.Amp.NormalGram.Yj_eq_gramProj | (intros; apply GlobalTheory.Amp.NormalGram.Yj_eq_gramProj <;> assumption)
end _root_.GlobalTheory.T
