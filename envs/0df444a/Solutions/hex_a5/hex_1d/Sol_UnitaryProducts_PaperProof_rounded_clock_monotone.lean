-- Prove2me | solution 1 for UnitaryProducts.PaperProof.rounded_clock_monotone
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:13:39.686814+00:00
-- url     : https://prove2.me/submissions/da463ec9-0d15-4bd2-aa55-b41a05b217d3

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_0d.hex_82.Def_UnitaryProducts_PaperProof_WalkCutFormula
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution : Monotone (fun t : ℝ ↦ (UnitStepsProse.clock t : ℝ)) := by
  intro x y hxy
  change ((⌊x + 1 / 2⌋ : ℤ) : ℝ) ≤ ((⌊y + 1 / 2⌋ : ℤ) : ℝ)
  exact Int.cast_le.mpr (Int.floor_mono (show x + 1 / 2 ≤ y + 1 / 2 by linarith))
end UnitaryProducts.PaperProof
