-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_isIsotropicLine_e__66688f5f968a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:26:17.030606+00:00
-- url     : https://prove2.me/submissions/c1194886-8e15-48ca-a902-39dc40a6f40e

import Mathlib
import Definitions.hex_0a.hex_ec.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_SAOpenStatement
import Definitions.hex_ef.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsClosedUnitaryOfComplex
import Theorems.hex_03.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_e__ne_zero_f5fff9b0352a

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
theorem _root_.solution : IsIsotropicLine (hypPlane E) (Submodule.span E {e₀ E}) := by
  refine ⟨finrank_span_singleton e₀_ne_zero, ?_⟩
  intro x hx
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
  simp [HermSpace.h, ReciprocityTheory.ChartRestriction.G.SA.hf, hypPlane, e₀, Fin.sum_univ_two]
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FiniteCovolume
