-- Prove2me | solution 1 for GlobalTheory.MaxCusp.exists_isMaximal_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:11:10.217128+00:00
-- url     : https://prove2.me/submissions/6ab394b6-f562-481a-9530-6a0f9a0cec34

import Mathlib
import Definitions.hex_04.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsLZBasis
import Definitions.hex_e8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HyperbolicFlagDataBasePoint
import Definitions.hex_b0.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IntegerRingSmulMemSubmodule
import Definitions.hex_d2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsMaximalMemSpan
import Theorems.hex_4e.hex_59.Thm_GlobalTheory_MaxCusp_exists_isMaximal_mem_span
import Theorems.hex_34.hex_9e.Thm_GlobalTheory_exists_cuspData_hyperbolic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MaxCusp
open NumberField Complex MeasureTheory Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.TorusFourier
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r d : ℕ}
namespace GlobalTheory.MaxCusp
theorem _root_.solution : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsCMField E)
    (X : DataX E 2) (d : ℕ) (u : Fin d → Fin 2 → E),
    X.dom.Nonempty ∧ 0 < d ∧ IsMaximal X.toData u := by
  obtain ⟨X, -, -, hX, ⟨ξ, hξ⟩, -⟩ := exists_cuspData_hyperbolic
  obtain ⟨d, u, hu, h⟩ := exists_isMaximal_mem_span X.toData hξ.2.1
  refine ⟨_, _, _, _, X, d, u, hX, Nat.pos_of_ne_zero ?_, hu⟩
  rintro rfl
  rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at h
  exact hξ.2.2 h
end GlobalTheory.MaxCusp
