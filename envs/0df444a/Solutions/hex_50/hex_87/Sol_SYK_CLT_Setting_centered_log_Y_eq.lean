-- Prove2me | solution 1 for SYK.CLT.Setting.centered_log_Y_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:07:52.955243+00:00
-- url     : https://prove2.me/submissions/91761578-7616-494a-b08d-36fd6c588b27

module
public import Definitions.hex_b6.hex_b1.Def_SYK_CLT_FiniteModel
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Normed
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Theorems.hex_73.hex_52.Thm_SYK_CLT_Setting_log_Y_eq
public import Theorems.hex_84.hex_3a.Thm_SYK_CLT_Setting_integral_log_Y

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
theorem _root_.solution (β : ℝ) (n : ℕ) (g : CouplingSpace (S.N n) q) :
    Real.log (S.Y β n g) -
        (∫ x, Real.log (S.Y β n x) ∂standardGaussianMeasure (S.N n) q) =
      Real.log (S.Z β n g) - S.meanLogZ β n := by
  rw [S.log_Y_eq, S.integral_log_Y]
  ring
end SYK.CLT.Setting
