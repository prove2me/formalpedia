-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhittakerCentral.sCen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:21:47.846484+00:00
-- url     : https://prove2.me/submissions/8211b7e8-4b1c-4021-bf5c-c752582f6779

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_6a.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerCentralCharacter
import Theorems.hex_2b.hex_6d.Thm_GlobalTheory_CompanionTheory_WhittakerCentral_whittaker_central_character_equivariance

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhittakerCentral
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.WhittakerCentral
theorem _root_.solution : Ad3.SchwartzSpaceL2.SCen := by
  intro F _ _ _ _ _ _ ψ _ μ₁ μ₂ _ _ φ _ a g
  exact whittaker_central_character_equivariance ψ μ₁ μ₂ φ a g
end GlobalTheory.CompanionTheory.WhittakerCentral
