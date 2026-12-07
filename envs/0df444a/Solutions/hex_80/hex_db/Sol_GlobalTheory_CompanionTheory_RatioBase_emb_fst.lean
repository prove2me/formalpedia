-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RatioBase.emb_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:24:59.924597+00:00
-- url     : https://prove2.me/submissions/19cdf3dd-f2f5-4fe5-8c0c-6e8ded3206fd

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_41.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityRatioFormula
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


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
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (u : (Fv F v)ˣ) (a : (AF F)ˣ) :
    ((emb v u * a : (AF F)ˣ) : AF F).1 = (a : AF F).1 :=
  one_mul (a : AF F).1
end GlobalTheory.CompanionTheory.RatioBase
