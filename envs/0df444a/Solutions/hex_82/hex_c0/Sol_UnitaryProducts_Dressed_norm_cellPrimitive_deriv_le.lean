-- Prove2me | solution 1 for UnitaryProducts.Dressed.norm_cellPrimitive_deriv_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:12:10.021019+00:00
-- url     : https://prove2.me/submissions/9aaadcf0-e743-4df9-abd4-b9f88163a466

module
public import Definitions.hex_e8.hex_86.Def_UnitaryProducts_Evolution_DuhamelIntegral
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_5e.hex_20.Def_UnitaryProducts_Evolution_PiecewiseDressedComparison
public import Theorems.hex_c1.hex_e9.Thm_UnitaryProducts_Dressed_hasDerivAt_cellPrimitive
public import Theorems.hex_45.hex_e2.Thm_UnitaryProducts_norm_evol_conj_le


set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts UnitaryProducts.Dressed
open scoped Matrix.Norms.L2Operator
open Complex Set MeasureTheory UnitaryProducts UnitaryProducts.Corrector Real
noncomputable section
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Dressed
theorem _root_.solution (h D : 𝕄) (hh : h.IsHermitian) (t : ℝ) :
    ‖deriv (cellPrimitive h D) t‖ ≤ |t-1/2| * ‖D‖ := by
  rw [(hasDerivAt_cellPrimitive h D t).deriv, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_evol_conj_le hh D t) (abs_nonneg _)
end UnitaryProducts.Dressed
