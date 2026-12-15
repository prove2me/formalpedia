-- Prove2me | solution 1 for YangMills.WilsonTransfer.block_joint_gate
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T10:27:57.744059+00:00
-- url     : https://prove2.me/submissions/f2118f53-22e7-4378-85fc-0dcf63d21d17

import Definitions.hex_01.hex_8b.Def_NormalizedBlockGate_Defs
open scoped BigOperators ComplexConjugate ComplexOrder
open Filter Topology Set MeasureTheory
open YangMills.WilsonTransfer

theorem solution :
    blockRatio ≤ Real.exp (-2 * blockDelta * blockStep) ∧
      blockRatio ≤ 1 - 2 * blockD / blockMajorant := by
  constructor
  · have hlin : (1 / 5 : ℝ) ≤ Real.exp (-(1 / 500 : ℝ)) := by
      have h0 := Real.add_one_le_exp (-(1 / 500 : ℝ))
      have h1 : (1 / 5 : ℝ) ≤ 1 + (-(1 / 500 : ℝ)) := by norm_num
      exact h1.trans (by simpa [add_comm] using h0)
    have heq : -2 * blockDelta * blockStep = -(1 / 500 : ℝ) := by
      norm_num [blockDelta, blockStep]
    rw [heq]
    exact hlin
  · norm_num [blockD, blockRatio, blockMajorant]
