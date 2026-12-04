-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QuotNorm.qIndep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:19:37.244003+00:00
-- url     : https://prove2.me/submissions/cd382fed-1947-4eaf-8b9a-e4e35e52c832

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_a1.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralNonnegNormaliserEq
import Definitions.hex_39.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CountIsInvInvariant
import Theorems.hex_a7.hex_19.Thm_GlobalTheory_CompanionTheory_QuotNorm_count_isInvInvariant
import Theorems.hex_0a.hex_30.Thm_GlobalTheory_CompanionTheory_QuotNorm_quotIntegral_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotNorm
namespace GlobalTheory.CompanionTheory.QuotNorm
theorem _root_.solution : PositivityTheory.Rg.BcB.G8.QIndep := by
  intro G _ _ _ _ _ μ _ _ H _ F ρ hF hFH hρ
  have := count_isInvInvariant H
  exact quotIntegral_eq (μG := μ) hF hFH hρ
end GlobalTheory.CompanionTheory.QuotNorm
