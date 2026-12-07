-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RatioBase.eventually_val_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:02:35.866077+00:00
-- url     : https://prove2.me/submissions/2f9974db-47a4-49ae-9a40-fe291eeaa5fd

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_41.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityRatioFormula
import Theorems.hex_66.hex_dc.Thm_GlobalTheory_CompanionTheory_RatioBase_val_eq_one_of_mul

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
namespace GlobalTheory.CompanionTheory.RatioBase
theorem _root_.solution (a : (AF F)ˣ) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, Valued.v ((a : AF F).2 v) = 1 := by
  filter_upwards [(a : AF F).2.2, ((a⁻¹ : (AF F)ˣ) : AF F).2.2] with v h1 h2
  exact val_eq_one_of_mul (IdeleGroup.finite_mul_inv a v) h1 h2
end GlobalTheory.CompanionTheory.RatioBase
