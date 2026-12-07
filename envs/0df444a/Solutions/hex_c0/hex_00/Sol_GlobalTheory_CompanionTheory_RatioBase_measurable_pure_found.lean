-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RatioBase.measurable_pure_found
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:01:17.068052+00:00
-- url     : https://prove2.me/submissions/048418ab-a57f-4f7d-8a45-b91ae31f25ed

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_41.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityRatioFormula
import Theorems.hex_c6.hex_d7.Thm_GlobalTheory_CompanionTheory_RatioBase_good_rv
import Theorems.hex_f9.hex_1a.Thm_GlobalTheory_CompanionTheory_RatioBase_continuous_pure
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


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
theorem _root_.solution (hG : Continuous G) (hg : ∀ v ∈ S, Continuous (g v)) (he : ∀ v, e v = 1 ∨ e v = -1) :
    Measurable (PositivityTheory.Rg.Base1.pure S G g fun v => rv v (e v)) :=
  (continuous_pure S hG hg (good_rv fun v => Or.inr (he v))).measurable
end GlobalTheory.CompanionTheory.RatioBase
