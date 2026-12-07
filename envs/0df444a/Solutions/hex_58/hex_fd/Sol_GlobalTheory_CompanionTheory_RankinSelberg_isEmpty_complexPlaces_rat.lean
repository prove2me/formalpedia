-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelberg.isEmpty_complexPlaces_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:18:53.396199+00:00
-- url     : https://prove2.me/submissions/6be51c47-03b0-44c5-98bc-922e7301fcb7

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_de.hex_84.Def_GroundTheory_GlobalFields_TateThesis_GaussianSchwartz
import Definitions.hex_01.hex_be.Def_GroundTheory_AutomorphicForms_GL2_SummableNormIffAndTsumEqCoset2
import Definitions.hex_f6.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaussianSchwartzBruhat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped Classical SchwartzMap
noncomputable section
namespace GlobalTheory.CompanionTheory.RankinSelberg
theorem _root_.solution : IsEmpty {w : InfinitePlace ℚ // IsComplex w} := by
  refine ⟨fun w => ?_⟩
  exact (not_isComplex_iff_isReal.2 (IsTotallyReal.isReal w.1)) w.2
end GlobalTheory.CompanionTheory.RankinSelberg
