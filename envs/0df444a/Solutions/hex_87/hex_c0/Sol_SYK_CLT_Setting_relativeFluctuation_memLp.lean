-- Prove2me | solution 1 for SYK.CLT.Setting.relativeFluctuation_memLp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:36:41.807776+00:00
-- url     : https://prove2.me/submissions/28e3b2e7-0df2-4e4b-826c-1ad9c107167b

module
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_5b.hex_1d.Def_SYK_CLT_Limit_RelativeCLT
public import Definitions.hex_45.hex_89.Def_SYK_CLT_Limit_EuclideanRelativeCLT
public import Theorems.hex_02.hex_77.Thm_SYK_CLT_Setting_Y_memLp


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open SYK.GaussianChaos
open SYK SYK.CLT
namespace SYK.CLT
namespace Setting
theorem _root_.solution {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) :
    MemLp (S.relativeFluctuation β n) 2
      (standardGaussianMeasure (S.N n) q) := by
  unfold Setting.relativeFluctuation
  exact ((S.Y_memLp β n).sub (memLp_const (1 : ℝ))).const_mul _
end Setting
end SYK.CLT
