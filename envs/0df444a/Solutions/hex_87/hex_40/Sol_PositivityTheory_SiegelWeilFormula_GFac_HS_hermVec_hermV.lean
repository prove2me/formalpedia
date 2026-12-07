-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.GFac.HS.hermVec_hermV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:54:41.026293+00:00
-- url     : https://prove2.me/submissions/b157e222-faaf-4c05-945a-7b8062559248

import Definitions.hex_59.hex_4d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_SigmaFiniteOfMp
import Definitions.hex_cb.hex_fd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_MapRestrictIntH
import Theorems.hex_bc.hex_29.Thm_PositivityTheory_SiegelWeilFormula_GFac_HS_hermVec_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.GFac PositivityTheory.SiegelWeilFormula.GFac.HS
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory
open GlobalTheory.CompanionTheory.SiegelND.Coef (hermInf hermFin hermV latH intH hermMap)
open GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.HermSd
open scoped TensorProduct ENNReal NNReal Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.SiegelWeilFormula.GFac.HS
theorem _root_.solution (σ : E →ₐ[F] E) {d : ℕ} (b : Module.Basis (Fin d) F E) (n : ℕ)
    (v : HeightOneSpectrum (𝓞 F)) (y : HermR (Af F) σ n) (i : Idx n d) :
    hermVec (Fv F v) σ b n (hermV σ v y) i = evalV F v (hermVec (Af F) σ b n y i) :=
  hermVec_map (evalV F v) σ b n y i
end PositivityTheory.SiegelWeilFormula.GFac.HS
