-- Prove2me | solution 1 for SYK.CLT.Setting.integral_Y
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:06:15.429154+00:00
-- url     : https://prove2.me/submissions/3aa183db-efa7-41ad-8d41-1a2e210793ad

module
public import Definitions.hex_b6.hex_b1.Def_SYK_CLT_FiniteModel
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Normed
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Theorems.hex_c2.hex_65.Thm_SYK_CLT_Setting_partition_moments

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
    (∫ g, S.Y β n g ∂standardGaussianMeasure (S.N n) q) = 1 := by
  change (∫ g, S.Z β n g / S.meanZ β n ∂standardGaussianMeasure (S.N n) q) = 1
  rw [integral_div]
  exact div_self (ne_of_gt (S.partition_moments β n).2.2)
end SYK.CLT.Setting
