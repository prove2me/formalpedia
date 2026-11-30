-- Prove2me | solution 1 for SYK.CLT.Setting.varianceZ_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:03:19.294052+00:00
-- url     : https://prove2.me/submissions/73c3b08f-68c9-4063-90bc-a76cc44bb283

module
public import Definitions.hex_b6.hex_b1.Def_SYK_CLT_FiniteModel
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Normed
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Theorems.hex_48.hex_50.Thm_SYK_CLT_realPartitionFunction_zero
attribute [local simp] SYK.CLT.realPartitionFunction_zero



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
theorem _root_.solution (n : ℕ) : S.varianceZ 0 n = 0 := by
  have hZ : S.Z 0 n = fun _ ↦ (1 : ℝ) := by
    funext g
    exact realPartitionFunction_zero (S.params n) (S.majorana n) g
  rw [varianceZ, hZ]
  calc
    variance (fun _ ↦ (1 : ℝ)) _ = variance (fun _ ↦ 1 + 0) _ := by
      congr 1
      funext g
      norm_num
    _ = variance (fun _ ↦ (0 : ℝ)) _ :=
      variance_const_add (by fun_prop) 1
    _ = 0 := variance_zero _
end SYK.CLT.Setting
