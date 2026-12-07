-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RatioBase.rest_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:07:17.117283+00:00
-- url     : https://prove2.me/submissions/1c7d3c5d-922b-46bd-830e-fb9f938cb24e

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_41.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityRatioFormula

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
theorem _root_.solution {S : Finset (HeightOneSpectrum (𝓞 F))} {G : Ainf F → ℝ} {g w : ∀ v : HeightOneSpectrum (𝓞 F), Fv F v → ℝ}
    (hG : ∀ y, 0 ≤ G y) (hg : ∀ v y, 0 ≤ g v y) (hw : Good w) (x₀ : Off S) (a : (AF F)ˣ) : 0 ≤ rest S G g w x₀ a :=
  mul_nonneg (mul_nonneg (hG _) (Finset.prod_nonneg fun v _ => hg v _))
    (finprod_nonneg fun x => finprod_nonneg fun _ => (hw x.1).2.2.1 _)
end GlobalTheory.CompanionTheory.RatioBase
