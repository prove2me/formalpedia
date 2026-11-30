-- Prove2me | solution 1 for SYK.CLT.Setting.Z_ge_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:04:51.372435+00:00
-- url     : https://prove2.me/submissions/8a46d334-5be7-4395-b2df-555098b82a04

module
public import Definitions.hex_b6.hex_b1.Def_SYK_CLT_FiniteModel
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Normed
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Theorems.hex_5d.hex_cd.Thm_SYK_CLT_realPartitionFunction_ge_one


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
    1 ≤ S.Z β n g :=
  realPartitionFunction_ge_one (S.params n) (S.majorana n) β g
end SYK.CLT.Setting
