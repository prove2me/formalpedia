-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RatioBase.good_wT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:01:06.57148+00:00
-- url     : https://prove2.me/submissions/cac44813-b07d-4a9f-b180-23d1270d1012

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_41.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityRatioFormula
import Theorems.hex_c6.hex_d7.Thm_GlobalTheory_CompanionTheory_RatioBase_good_rv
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
theorem _root_.solution (he : ∀ v, e v = 1 ∨ e v = -1) (T : Finset (Off S)) : Good (wT e S T) := by
  intro v
  unfold wT
  split_ifs
  · exact good_rv (e := e) (fun v => Or.inr (he v)) v
  · exact good_rv (e := fun _ => 0) (fun _ => Or.inl rfl) v
end GlobalTheory.CompanionTheory.RatioBase
