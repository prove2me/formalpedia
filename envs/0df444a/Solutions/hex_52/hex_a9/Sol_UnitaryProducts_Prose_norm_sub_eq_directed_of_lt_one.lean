-- Prove2me | solution 1 for UnitaryProducts.Prose.norm_sub_eq_directed_of_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:05:10.698539+00:00
-- url     : https://prove2.me/submissions/c05afd99-750e-4c12-b74d-d8911c243cf8

module
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_26.hex_5d.Def_UnitaryProducts_Approximation_JRSComparison
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Theorems.hex_65.hex_f2.Thm_UnitaryProducts_norm_le_one_of_isStarProjection
public import Theorems.hex_eb.hex_de.Thm_UnitaryProducts_norm_sub_le_directed_of_lt_one


set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Set MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {P Q : 𝕄}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hclose : ‖P - Q‖ < 1) :
    ‖P - Q‖ = ‖(1 - Q) * P‖ := by
  apply le_antisymm (norm_sub_le_directed_of_lt_one hP hQ hclose)
  rw [show (1 - Q) * P = (P - Q) * P by rw [sub_mul, one_mul, sub_mul, hP.isIdempotentElem.eq]]
  exact (norm_mul_le _ _).trans
    ((mul_le_mul_of_nonneg_left (norm_le_one_of_isStarProjection hP) (norm_nonneg _)).trans_eq
      (mul_one _))
end UnitaryProducts.Prose
