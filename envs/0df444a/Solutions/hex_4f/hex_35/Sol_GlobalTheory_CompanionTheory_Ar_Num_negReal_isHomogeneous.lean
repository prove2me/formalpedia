-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.negReal_isHomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:51:57.666511+00:00
-- url     : https://prove2.me/submissions/c5d9d359-ac86-4cfd-8b33-42eae74cc30c

import Mathlib
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_55.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyBundles
import Definitions.hex_46.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HasExpansionOfMemSpan
import Theorems.hex_c8.hex_75.Thm_GroundTheory_Arith_Toric_LowerBound_neg
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Num
theorem _root_.solution {N n : ℕ} {P : MvPolynomial (Fin N) ℤ} (hP : P.IsHomogeneous n) :
    (negReal N P).IsHomogeneous n := by
  have h := hP.aeval (S := ℝ) (n := 1) (fun i => (-X i : MvPolynomial (Fin N) ℝ))
    (fun i => (isHomogeneous_X ℝ i).neg)
  simpa [negReal] using h
end GlobalTheory.CompanionTheory.Ar.Num
