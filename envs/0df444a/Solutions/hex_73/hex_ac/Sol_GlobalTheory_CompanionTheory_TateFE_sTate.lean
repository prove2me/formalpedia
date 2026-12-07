-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TateFE.sTate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:21:32.437531+00:00
-- url     : https://prove2.me/submissions/648d63ea-655d-4671-a3a2-359a4d4e9e50

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_c5.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLocalTateIntegral
import Theorems.hex_ac.hex_35.Thm_GlobalTheory_CompanionTheory_TateFE_first_form
import Theorems.hex_2f.hex_04.Thm_GlobalTheory_CompanionTheory_TateFE_second_form

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TateFE
namespace GlobalTheory.CompanionTheory.TateFE
theorem _root_.solution : STate := by
  intro F _ _ _ _ _ _ ψ hψ χ hχ f hf s h0 h1
  exact ⟨first_form hψ hχ hf h0 h1, second_form hψ hχ hf h0 h1⟩
end GlobalTheory.CompanionTheory.TateFE
