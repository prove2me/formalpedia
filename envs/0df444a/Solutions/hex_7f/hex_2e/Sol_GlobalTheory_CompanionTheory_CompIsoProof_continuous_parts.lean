-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CompIsoProof.continuous_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:40:10.821432+00:00
-- url     : https://prove2.me/submissions/bbd83568-3108-458c-aa5c-277ae06e3aa7

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_5e.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCoordinate
import Theorems.hex_99.hex_65.Thm_GlobalTheory_CompanionTheory_CompIsoProof_continuous_glMap
import Theorems.hex_20.hex_13.Thm_GlobalTheory_CompanionTheory_CompIsoProof_continuous_coordinate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CompIsoProof
variable {E : Type} [Field E] {a : ℕ}
variable [NumberField E]
variable [IsTotallyComplex E]
namespace GlobalTheory.CompanionTheory.CompIsoProof
theorem _root_.solution : Continuous (parts : GA E a → _) :=
  (continuous_pi fun v => continuous_glMap (cV v) (continuous_coordinate v) a).prodMk
    (continuous_glMap (pFin E) continuous_snd a)
end GlobalTheory.CompanionTheory.CompIsoProof
