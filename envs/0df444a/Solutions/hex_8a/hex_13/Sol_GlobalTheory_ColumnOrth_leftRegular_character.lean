-- Prove2me | solution 1 for GlobalTheory.ColumnOrth.leftRegular_character
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:38:02.772913+00:00
-- url     : https://prove2.me/submissions/1c699830-2d81-4d48-b0d6-9e30f9453cde

import Mathlib
import Definitions.hex_57.hex_fa.Def_Formalism_LocalToGlobal_Columns_GoodXgFin
import Definitions.hex_70.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CyclicSplitting_IrrDecomp
import Definitions.hex_bf.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumIrrCharOneMulIrrCharColumnOrthogonality

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.DIV
open GlobalTheory GlobalTheory.ColumnOrth
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
namespace GlobalTheory.ColumnOrth
theorem _root_.solution (g : G) :
    (Representation.leftRegular ℂ G).character g = if g = 1 then (Fintype.card G : ℂ) else 0 := by
  classical
  unfold Representation.character
  rw [LinearMap.trace_eq_matrix_trace ℂ (MonoidAlgebra.basis G ℂ), Matrix.trace]
  by_cases h : g = 1
  · subst h
    simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hx : g * x ≠ x := by simpa using h
    simp [Matrix.diag, LinearMap.toMatrix_apply, MonoidAlgebra.basis, hx]
end GlobalTheory.ColumnOrth
