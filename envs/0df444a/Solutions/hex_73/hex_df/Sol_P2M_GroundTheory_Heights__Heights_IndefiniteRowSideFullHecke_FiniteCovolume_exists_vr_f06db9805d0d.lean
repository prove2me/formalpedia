-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_exists_vr_f06db9805d0d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:26:12.960807+00:00
-- url     : https://prove2.me/submissions/4fe267bc-dd9e-4fdc-996f-2fe4f7a04d58

import Mathlib
import Definitions.hex_0a.hex_ec.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_SAOpenStatement
import Definitions.hex_ef.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsClosedUnitaryOfComplex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FiniteCovolume
open NumberField Matrix MeasureTheory
open scoped ENNReal ComplexOrder TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FiniteCovolume
theorem _root_.solution : ∃ vr : ℝ,
    Submodule.span ℚ {x : E | IsIntegral ℤ x ∧ ∀ φ : E →+* ℂ, ‖φ x‖ ≤ vr} = ⊤ := by
  classical
  refine ⟨∑ i, ∑ φ : E →+* ℂ, ‖φ (integralBasis E i)‖, eq_top_iff.2 ?_⟩
  rw [← (integralBasis E).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  refine ⟨?_, fun φ => ?_⟩
  · rw [integralBasis_apply]
    exact RingOfIntegers.isIntegral_coe _
  · calc ‖φ (integralBasis E i)‖ ≤ ∑ φ' : E →+* ℂ, ‖φ' (integralBasis E i)‖ :=
          Finset.single_le_sum (f := fun φ' : E →+* ℂ => ‖φ' (integralBasis E i)‖)
            (fun _ _ => norm_nonneg _) (Finset.mem_univ φ)
      _ ≤ _ :=
          Finset.single_le_sum (f := fun i' => ∑ φ' : E →+* ℂ, ‖φ' (integralBasis E i')‖)
            (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FiniteCovolume
