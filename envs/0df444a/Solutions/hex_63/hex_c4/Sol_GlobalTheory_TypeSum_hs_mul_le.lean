-- Prove2me | solution 1 for GlobalTheory.TypeSum.hs_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T21:02:48.766723+00:00
-- url     : https://prove2.me/submissions/2733e6b6-5e2f-431b-98f8-d4d22e1563e5

import Mathlib
import Definitions.hex_62.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicitySpaceEqZeroOfLowestKTypes
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_61.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SchurOrthogonalityIndefiniteUnitaryGroup
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_c1.hex_94.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexificationHolds
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_61.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsKStableOnKFiniteVectors
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined
open scoped InnerProductSpace ContDiff Topology
open GlobalTheory GlobalTheory.TypeSum
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ε : Fin n → Bool} {σ : Mx n → (H →L[ℂ] H)}
theorem solution (a b : Mx n) : hs (a * b) ≤ hs a * hs b := by
  unfold hs
  have cs : ∀ i j, ‖(a * b) i j‖ ^ 2 ≤ (∑ k, ‖a i k‖ ^ 2) * (∑ k, ‖b k j‖ ^ 2) := by
    intro i j
    rw [Matrix.mul_apply]
    calc ‖∑ k, a i k * b k j‖ ^ 2 ≤ (∑ k, ‖a i k‖ * ‖b k j‖) ^ 2 := by
          gcongr
          exact (norm_sum_le _ _).trans (le_of_eq (by simp [norm_mul]))
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  calc ∑ i, ∑ j, ‖(a * b) i j‖ ^ 2 ≤ ∑ i, ∑ j, (∑ k, ‖a i k‖ ^ 2) * (∑ k, ‖b k j‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => cs i j
    _ = (∑ i, ∑ k, ‖a i k‖ ^ 2) * (∑ k, ∑ j, ‖b k j‖ ^ 2) := by
        rw [Finset.sum_comm (f := fun k j => ‖b k j‖ ^ 2), Finset.sum_mul_sum]
