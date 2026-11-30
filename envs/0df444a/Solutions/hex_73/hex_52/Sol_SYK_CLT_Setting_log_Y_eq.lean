-- Prove2me | solution 1 for SYK.CLT.Setting.log_Y_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:06:11.913149+00:00
-- url     : https://prove2.me/submissions/af25995d-7ac2-4628-8078-0c429d6515b5

module
public import Definitions.hex_b6.hex_b1.Def_SYK_CLT_FiniteModel
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Normed
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Theorems.hex_a1.hex_cb.Thm_SYK_CLT_Setting_Z_ge_one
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
theorem _root_.solution (β : ℝ) (n : ℕ) (g : CouplingSpace (S.N n) q) :
    Real.log (S.Y β n g) = Real.log (S.Z β n g) - Real.log (S.meanZ β n) :=
  Real.log_div (ne_of_gt (lt_of_lt_of_le zero_lt_one (S.Z_ge_one β n g)))
    (ne_of_gt (S.partition_moments β n).2.2)
end SYK.CLT.Setting
