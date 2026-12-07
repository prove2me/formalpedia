-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RatioBase.summable_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:27:12.492915+00:00
-- url     : https://prove2.me/submissions/a7f39c47-e328-4c9f-8c7a-fc8faf3d0a78

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_41.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityRatioFormula
import Theorems.hex_c2.hex_20.Thm_GlobalTheory_CompanionTheory_RatioBase_exists_not_ge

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
open Classical
namespace GlobalTheory.CompanionTheory.RatioBase
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (e : ℝ) (s : Fv F v) :
    Summable fun i : ℕ => if Ge v i s then e ^ i else 0 := by
  obtain ⟨N, hN⟩ := exists_not_ge s
  refine summable_of_finite_support ((Set.finite_Iic N).subset fun i hi => ?_)
  by_contra h
  exact hi (if_neg (hN i (not_le.1 h)))
end GlobalTheory.CompanionTheory.RatioBase
