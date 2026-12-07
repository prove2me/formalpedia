-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.ThetaDictR.PureA.ev_int_F
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:49:37.336201+00:00
-- url     : https://prove2.me/submissions/3cfd6c26-9f82-4184-b007-6e1575e56613

import Definitions.hex_92.hex_9d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaPlaces_RelReal
import Definitions.hex_93.hex_06.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaPlaces_BasisReprMap
import Theorems.hex_66.hex_62.Thm_PositivityTheory_SiegelWeilFormula_ThetaDictR_PureA_ev_int_adele
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Filter
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.ThetaDictR PositivityTheory.SiegelWeilFormula.ThetaDictR.PureA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.SiegelWeilFormula.ThetaDictR.PureA
theorem _root_.solution (f : F) :
    ∀ᶠ v in cofinite, algebraMap F (HeckeCharacterZeroLocus.SiegelWeilU.Fv F v) f ∈ (v : HeightOneSpectrum (𝓞 F)).adicCompletionIntegers F := by
  filter_upwards [ev_int_adele (algebraMap F (HeckeCharacterZeroLocus.SiegelWeilU.AF F) f)] with v hv
  rwa [AlgHom.commutes] at hv
end PositivityTheory.SiegelWeilFormula.ThetaDictR.PureA
