-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RatioBase.pure_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:28:15.8965+00:00
-- url     : https://prove2.me/submissions/0c9b8c2d-ec14-4063-bed8-e78d0a046708

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_41.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityRatioFormula
import Theorems.hex_53.hex_5c.Thm_GlobalTheory_CompanionTheory_RatioBase_finite_mulSupport_off
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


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
    (hw : Good w) (x₀ : Off S) (a : (AF F)ˣ) :
    PositivityTheory.Rg.Base1.pure S G g w a = ENNReal.ofReal (rest S G g w x₀ a * w x₀.1 ((a : AF F).2 x₀.1)) := by
  unfold PositivityTheory.Rg.Base1.pure rest
  rw [← mul_finprod_cond_ne x₀ (finite_mulSupport_off hw a S)]
  congr 1
  ring
end GlobalTheory.CompanionTheory.RatioBase
