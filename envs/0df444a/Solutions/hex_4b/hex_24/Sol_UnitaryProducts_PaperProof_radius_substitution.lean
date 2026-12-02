-- Prove2me | solution 1 for UnitaryProducts.PaperProof.radius_substitution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:42:06.908219+00:00
-- url     : https://prove2.me/submissions/3d91a00c-63b2-4def-9204-d442465985eb

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
public import Theorems.hex_2a.hex_8d.Thm_UnitaryProducts_walkLogDenom_halfAngle
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set MeasureTheory
open UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution (w u : ℝ) :
    1 - 2 * u * (1 - u) * (1 - Real.cos (w / 2)) = radius w (2 * u - 1) := by
  rw [walkLogDenom_halfAngle]
  dsimp [radius]
  ring
end UnitaryProducts.PaperProof
