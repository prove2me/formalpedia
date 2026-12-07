-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhittakerPsi.sPsi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:53.70795+00:00
-- url     : https://prove2.me/submissions/f4bbc1af-a813-4a46-b9f5-5368d7bba573

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_30.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralAddRightMulChar
import Definitions.hex_eb.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerAdditiveCharacterEquivariance
import Theorems.hex_b1.hex_11.Thm_GlobalTheory_CompanionTheory_WhittakerPsi_whittaker_upper_unipotent_equivariance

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhittakerPsi
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.WhittakerPsi
theorem _root_.solution : SPsi := by
  intro F _ _ _ _ _ _ ψ _ μ₁ μ₂ _ _ φ _ x g
  exact whittaker_upper_unipotent_equivariance ψ μ₁ μ₂ φ x g
end GlobalTheory.CompanionTheory.WhittakerPsi
