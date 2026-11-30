-- Prove2me | solution 1 for SYK.CLT.Setting.log_Y_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:06:36.766574+00:00
-- url     : https://prove2.me/submissions/3391ae25-408e-4630-b365-2cdad115d8e5

module
public import Definitions.hex_b6.hex_b1.Def_SYK_CLT_FiniteModel
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Normed
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Theorems.hex_c2.hex_65.Thm_SYK_CLT_Setting_partition_moments
public import Theorems.hex_73.hex_52.Thm_SYK_CLT_Setting_log_Y_eq

set_option autoImplicit true
@[expose] public section
public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal
open scoped Matrix.Norms.Operator
open SYK SYK.CLT
attribute [instance] Setting.fintype Setting.decidableEq Setting.nonempty
open SYK.CLT.Setting
variable {q : ℕ} (S : Setting q)
namespace SYK.CLT.Setting
theorem _root_.solution (β : ℝ) (n : ℕ) :
    Integrable (fun g ↦ Real.log (S.Y β n g))
      (standardGaussianMeasure (S.N n) q) := by
  simp_rw [S.log_Y_eq β n]
  exact (S.partition_moments β n).2.1.sub (integrable_const _)
end SYK.CLT.Setting
