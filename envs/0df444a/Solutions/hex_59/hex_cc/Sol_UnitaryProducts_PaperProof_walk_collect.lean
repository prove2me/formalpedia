-- Prove2me | solution 1 for UnitaryProducts.PaperProof.walk_collect
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:20:33.490094+00:00
-- url     : https://prove2.me/submissions/5841b7e2-dc3c-422f-9760-93df65e3aca9

module
public import Definitions.hex_61.hex_23.Def_UnitaryProducts_PaperProof_ScalarGapLimits
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
public import Definitions.hex_6a.hex_01.Def_UnitaryProducts_PaperProof_WalkCoefficients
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
open Real Set Filter
open scoped Topology
open UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution (w E L M : ℝ) :
    uniform_c0 w * (walkLogSlope w * E) +
      (1 / 24 + frameBound w) *
        (walkLogSlope w * M + L ^ 2 / Real.cos (w / 4) ^ 2) +
      (uniform_c1 w + frameBound w - frameBound 0) * (walkLogSlope w * L) ^ 2 +
      2 * frameLip w * L * (walkLogSlope w * L) =
    uniform_c0 w * walkLogSlope w * E + walkUniformSecond w * M +
      walk_square w * L ^ 2 := by
  dsimp [walkUniformSecond, walk_square]
  ring
end UnitaryProducts.PaperProof
