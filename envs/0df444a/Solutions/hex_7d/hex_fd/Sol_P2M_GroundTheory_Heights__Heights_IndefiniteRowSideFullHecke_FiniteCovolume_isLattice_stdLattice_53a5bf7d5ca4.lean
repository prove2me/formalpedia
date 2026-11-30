-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_isLattice_stdLattice_53a5bf7d5ca4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T20:39:03.702557+00:00
-- url     : https://prove2.me/submissions/afb0357d-4ffe-4b2e-8844-30d1b33fc58b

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
theorem _root_.solution : IsLattice (stdLattice E N) := by
  refine ⟨Submodule.fg_span (Set.finite_range _), ?_⟩
  rw [stdLattice, Submodule.span_span_of_tower]
  rw [show (Set.range fun i : Fin N => (Pi.single i 1 : Fin N → E)) =
      Set.range (Pi.basisFun E (Fin N)) by ext; simp [Pi.basisFun_apply]]
  exact (Pi.basisFun E (Fin N)).span_eq
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FiniteCovolume
