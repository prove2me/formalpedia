-- Prove2me | solution 1 for YangMills.WilsonTransfer.block_rate_bound
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T10:25:47.868657+00:00
-- url     : https://prove2.me/submissions/bf914800-e96b-4510-86e5-a0a0298e5687

import Definitions.hex_01.hex_8b.Def_NormalizedBlockGate_Defs
open scoped BigOperators ComplexConjugate ComplexOrder
open Filter Topology Set MeasureTheory
open YangMills.WilsonTransfer

namespace YangMills.WilsonTransfer

lemma log_five_ge_one : 1 ≤ Real.log 5 := by
  have he : (1 : ℝ) = Real.log (Real.exp 1) := by simp
  rw [he]
  exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans (by norm_num))
end YangMills.WilsonTransfer

open scoped BigOperators ComplexConjugate ComplexOrder
open Filter Topology Set MeasureTheory
open YangMills.WilsonTransfer

theorem solution : blockDelta ≤ YangMills.RGRedTeam.physicalRate blockRatio blockStep := by
  rw [YangMills.RGRedTeam.physicalRate_eq, YangMills.RGRedTeam.latticeGap]
  have hrw : (-Real.log blockRatio) / blockStep = 10 * Real.log 5 := by
    simp [blockRatio, blockStep, Real.log_inv]
    ring
  rw [blockDelta, hrw]
  have h5 := log_five_ge_one
  nlinarith
