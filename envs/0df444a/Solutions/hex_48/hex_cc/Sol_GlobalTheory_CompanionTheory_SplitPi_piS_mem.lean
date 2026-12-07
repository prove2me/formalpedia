-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SplitPi.piS_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:21:42.418839+00:00
-- url     : https://prove2.me/submissions/c17c6ae1-e1ae-49ad-9692-e98337c0b44a

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_b4.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitRepresentationHypothesis
import Definitions.hex_38.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitInducedRepresentationHypothesis
import Theorems.hex_c6.hex_62.Thm_GlobalTheory_CompanionTheory_SplitPi_det_ne
import Theorems.hex_a1.hex_0c.Thm_GlobalTheory_CompanionTheory_SplitPi_det_normalized_determinant_one
import Theorems.hex_3d.hex_75.Thm_GlobalTheory_CompanionTheory_SplitPi_sbe_shift
import Theorems.hex_8c.hex_33.Thm_GlobalTheory_CompanionTheory_SplitPi_piS_eq
import Theorems.hex_99.hex_6c.Thm_GlobalTheory_CompanionTheory_SplitRep_good_all
import Theorems.hex_51.hex_76.Thm_GlobalTheory_CompanionTheory_SplitRep_sbe_const_mul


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
theorem _root_.solution [CharZero F] {χ : AddChar F Circle} (hχ : Continuous χ) (hχ1 : χ ≠ 1) (c₁ : Fˣ →* ℂˣ)
    {Φ : F × F → ℂ} (hΦ : Φ ∈ SBE (F × F)) (h : GL (Fin 2) F) : piS χ c₁ h Φ ∈ SBE (F × F) := by
  rw [piS_eq]
  exact sbe_const_mul _
    ((good_all hχ hχ1 (det_normalized_determinant_one h)).2 1 Matrix.det_one _ (sbe_shift (det_ne h) hΦ)).1
end GlobalTheory.CompanionTheory.SplitPi
