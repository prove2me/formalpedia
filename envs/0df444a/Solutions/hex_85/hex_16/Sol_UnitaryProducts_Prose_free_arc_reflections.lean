-- Prove2me | solution 1 for UnitaryProducts.Prose.free_arc_reflections
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:41:31.128153+00:00
-- url     : https://prove2.me/submissions/ce3cffe5-007d-4eb9-b6fc-631e10070f27

module
public import Definitions.hex_30.hex_7e.Def_UnitaryProducts_Prose_ResidualAlgebra
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_ac.hex_98.Def_UnitaryProducts_Prose_WalkComparisonJRS
public import Definitions.hex_b2.hex_77.Def_UnitaryProducts_Prose_SyncSteps

set_option autoImplicit true
@[expose] public section
public section
open Complex Real Set MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution (θ : ℝ) :
    Real.sin ((2 * π - θ) / 2) = Real.sin (θ / 2) ∧
      Real.cos ((2 * π - θ) / 4) = Real.sin (θ / 4) ∧
      Real.cos ((2 * π - θ) / 2) = -Real.cos (θ / 2) := by
  have hhalf : (2 * π - θ) / 2 = π - θ / 2 := by ring
  have hquarter : (2 * π - θ) / 4 = π / 2 - θ / 4 := by ring
  rw [hhalf, hquarter, Real.sin_pi_sub, Real.cos_pi_div_two_sub, Real.cos_pi_sub]
  exact ⟨rfl, rfl, rfl⟩
end UnitaryProducts.Prose
