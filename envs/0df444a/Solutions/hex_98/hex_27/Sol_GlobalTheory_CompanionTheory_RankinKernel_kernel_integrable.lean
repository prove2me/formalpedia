-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinKernel.kernel_integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:48:50.878104+00:00
-- url     : https://prove2.me/submissions/fb5b6fff-2763-4319-ae96-be08edf024ab

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1e.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalFourth
import Theorems.hex_68.hex_66.Thm_GlobalTheory_CompanionTheory_RankinKernel_measurable_Kr
import Theorems.hex_3a.hex_bb.Thm_GlobalTheory_CompanionTheory_RankinKernel_integrableOn_Kr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField Ad3 Ad3.R
open scoped ValuativeRel ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinKernel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.RankinKernel
theorem _root_.solution : A4 := by
  intro F _ _ _ _ _ _ ψ hψ ν c hν hc s hs
  exact ⟨measurable_Kr hν hc s, fun B hB => integrableOn_Kr ψ hν hc hs hB⟩
end GlobalTheory.CompanionTheory.RankinKernel
