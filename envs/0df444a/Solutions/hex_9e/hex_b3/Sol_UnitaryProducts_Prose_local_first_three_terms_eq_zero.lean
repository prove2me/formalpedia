-- Prove2me | solution 1 for UnitaryProducts.Prose.local_first_three_terms_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:08:03.673262+00:00
-- url     : https://prove2.me/submissions/2c5ffb37-cc5a-49cc-85ed-64f1852c8bcd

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
theorem _root_.solution (K₀ D Y Yd : 𝕄) (τ : ℝ)
    (heq : Yd + I • (K₀ * Y - Y * K₀) = τ • D) :
    τ • D - Yd - I • (K₀ * Y - Y * K₀) = 0 := by
  rw [sub_sub, ← heq, sub_self]
end UnitaryProducts.Prose
