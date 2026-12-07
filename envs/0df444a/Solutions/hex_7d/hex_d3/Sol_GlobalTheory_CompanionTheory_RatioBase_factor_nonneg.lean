-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RatioBase.factor_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:32:11.931605+00:00
-- url     : https://prove2.me/submissions/e3ac5448-079f-4eca-8446-60f4e0a81c9f

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_41.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityRatioFormula
import Theorems.hex_ea.hex_99.Thm_GlobalTheory_CompanionTheory_RatioBase_q_lt_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open GroundTheory.Global PositivityTheory.Rg.Base1
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RatioBase
variable {F : Type} [Field F] [NumberField F]
attribute [-instance] HeckeCharacterZeroLocus.SiegelWeilU.measAF
variable {S : Finset (HeightOneSpectrum (𝓞 F))} {G : Ainf F → ℝ} {g : ∀ v : HeightOneSpectrum (𝓞 F), Fv F v → ℝ}
  {e : HeightOneSpectrum (𝓞 F) → ℝ}
namespace GlobalTheory.CompanionTheory.RatioBase
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {s : ℝ} (hs : 0 < s) :
    0 ≤ 1 - ε * (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) := by
  have hx := q_lt_one v hs
  have hq : (0 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) := by positivity
  rcases hε with rfl | rfl <;> linarith
end GlobalTheory.CompanionTheory.RatioBase
