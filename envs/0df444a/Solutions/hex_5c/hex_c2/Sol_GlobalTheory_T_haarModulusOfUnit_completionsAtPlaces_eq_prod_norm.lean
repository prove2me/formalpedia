-- Prove2me | solution 1 for GlobalTheory.T.haarModulusOfUnit_completionsAtPlaces_eq_prod_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:58:45.897054+00:00
-- url     : https://prove2.me/submissions/02e42dff-7afe-4772-8127-0619e14db3cc

import Mathlib
import Definitions.hex_a3.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarModulusOfUnitCompletionsAtPlacesEqProdNorm
import Mathlib
import Definitions.hex_23.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecCEApply
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_2b.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarModulusOfUnitCompletionsAtPlacesEqProdNormStatement
import Theorems.hex_9e.hex_91.Thm_GlobalTheory_ModuPiLocal_modu_sPart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Matrix NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.ModuLR
open scoped NNReal ENNReal TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (x : SPart F S), IsUnit x → (modu (SPart F S) x : ℝ) = ∏ v : S, ‖x v‖ := by
  first | exact @GlobalTheory.ModuPiLocal.modu_sPart | exact GlobalTheory.ModuPiLocal.modu_sPart | (intros; apply GlobalTheory.ModuPiLocal.modu_sPart <;> assumption)
end _root_.GlobalTheory.T
