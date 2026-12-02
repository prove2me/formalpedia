-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cube_antiderivative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:08:51.435133+00:00
-- url     : https://prove2.me/submissions/fd1d3a24-d411-44d5-9719-65731e0e8160

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
public import Theorems.hex_33.hex_02.Thm_UnitaryProducts_Prose_chord_cube_antiderivative
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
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
theorem _root_.solution {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) (v : ℝ) :
    HasDerivAt (fun v : ℝ ↦ v / (Real.cos (w / 4) ^ 2 * Real.sqrt (radius w v)))
      (1 / Real.sqrt (radius w v) ^ 3) v := by
  simpa only [radius, mul_comm (Real.sin (w / 4) ^ 2)] using
    chord_cube_antiderivative hw0 hw v
end UnitaryProducts.PaperProof
