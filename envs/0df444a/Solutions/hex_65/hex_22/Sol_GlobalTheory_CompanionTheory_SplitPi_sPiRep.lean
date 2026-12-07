-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SplitPi.sPiRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:52:43.566819+00:00
-- url     : https://prove2.me/submissions/ff273225-35a1-42da-bc21-ad0fea6020c7

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_b4.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitRepresentationHypothesis
import Definitions.hex_38.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitInducedRepresentationHypothesis
import Theorems.hex_48.hex_cc.Thm_GlobalTheory_CompanionTheory_SplitPi_piS_mem
import Theorems.hex_1c.hex_ba.Thm_GlobalTheory_CompanionTheory_SplitPi_piS_mul
import Theorems.hex_a7.hex_dc.Thm_GlobalTheory_CompanionTheory_SplitPi_wcS_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitPi
open GlobalTheory.CompanionTheory.SplitRep
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.SplitPi
theorem _root_.solution : SPiRep := by
  intro F _ _ _ _ _ _ _ χ hχ hχ1 c₁ c₂ _ _ Φ hΦ g h
  refine ⟨?_, piS_mem hχ hχ1 c₁ hΦ h⟩
  rw [wcS_eq, wcS_eq, piS_mul hχ hχ1 c₁ hΦ g h]
end GlobalTheory.CompanionTheory.SplitPi
