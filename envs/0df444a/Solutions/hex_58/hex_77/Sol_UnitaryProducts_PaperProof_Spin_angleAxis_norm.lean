-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.angleAxis_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:28:22.295505+00:00
-- url     : https://prove2.me/submissions/90131867-084f-4a45-b5c5-c1a8217c0c03

module
public import Definitions.hex_35.hex_68.Def_UnitaryProducts_PaperProof_SpinRemainders
public import Definitions.hex_2f.hex_d3.Def_UnitaryProducts_PaperProof_SpinUniform
public import Theorems.hex_7c.hex_dd.Thm_UnitaryProducts_PaperProof_Spin_xz_norm_sq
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
open Real Set Filter Asymptotics Complex Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution (α : ℝ) : ‖angleAxis α‖ = 1 := by
  have hh := xz_norm_sq (Real.cos α) (-Real.sin α)
  rw [neg_sq, Real.cos_sq_add_sin_sq] at hh
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa [angleAxis] using hh)
end UnitaryProducts.PaperProof.Spin
