-- Prove2me | solution 1 for UnitaryProducts.norm_evalCLM_apply_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:04:07.459634+00:00
-- url     : https://prove2.me/submissions/425926d6-0947-4099-8a2e-7f2bce0de6fe

module
public import Mathlib
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Theorems.hex_de.hex_a6.Thm_UnitaryProducts_evalCLM_apply

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Complex Set MeasureTheory NormedSpace
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution (v : EuclideanSpace ℂ (Fin d)) (X : 𝕄) :
    ‖evalCLM v X‖ ≤ ‖X‖ * ‖v‖ := by
  rw [evalCLM_apply, ← Matrix.l2_opNorm_toEuclideanCLM X]
  exact ContinuousLinearMap.le_opNorm _ _
end UnitaryProducts
