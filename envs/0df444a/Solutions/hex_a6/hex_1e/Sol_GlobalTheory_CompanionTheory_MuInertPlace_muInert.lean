-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MuInertPlace.muInert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:04:21.519552+00:00
-- url     : https://prove2.me/submissions/1b1af67c-9d88-4e07-91bf-952eaae6ff93

import Mathlib
import Definitions.hex_9b.hex_ef.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviMatchingWords_SplitPlaceGeneratorPowers
import Definitions.hex_19.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicityInert
import Theorems.hex_31.hex_82.Thm_GlobalTheory_CompanionTheory_MuInertPlace_match_indep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open GlobalTheory.BCT GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MuInertPlace
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CompanionTheory.MuInertPlace
theorem _root_.solution : PositivityTheory.Rg.BcB.F.MLM.MuInert := by
  intro E _ _ _ n a b w hw μ μ' f φ
  exact match_indep hw μ μ' f φ
end GlobalTheory.CompanionTheory.MuInertPlace
