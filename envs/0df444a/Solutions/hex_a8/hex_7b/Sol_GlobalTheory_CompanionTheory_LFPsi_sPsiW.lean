-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LFPsi.sPsiW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:25:39.487648+00:00
-- url     : https://prove2.me/submissions/446d0965-c373-4e08-9f76-b2f47ccd0476

import Mathlib
import Definitions.hex_20.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_SSmoothW
import Definitions.hex_dc.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalWhittakerCharacter
import Theorems.hex_84.hex_67.Thm_GlobalTheory_CompanionTheory_LFPsi_wp_uni

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFPsi
open Ad3 Ad3.LFS
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.LFPsi
theorem _root_.solution : SPsiW := by
  intro F _ _ _ _ _ _ ψ ν W' Φ hyp x y z g
  obtain ⟨-, -, ⟨V', hV, hW⟩, -⟩ := hyp
  exact wp_uni ψ W' Φ (hV.psi W' hW) x y z g
end GlobalTheory.CompanionTheory.LFPsi
