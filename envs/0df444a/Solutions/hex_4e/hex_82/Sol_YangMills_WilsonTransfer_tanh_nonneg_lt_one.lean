-- Prove2me | solution 1 for YangMills.WilsonTransfer.tanh_nonneg_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T10:23:11.304749+00:00
-- url     : https://prove2.me/submissions/7e221272-084f-4579-bafb-43172a50b0a5

import Definitions.hex_23.hex_eb.Def_NormalizedFiniteTransfer_Defs
open scoped BigOperators ComplexConjugate ComplexOrder
open Filter Topology Set MeasureTheory
open YangMills.WilsonTransfer

theorem solution {K : ℝ} (hK : 0 ≤ K) : 0 ≤ Real.tanh K ∧ Real.tanh K < 1 := by
  refine ⟨?_, Real.tanh_lt_one K⟩
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr hK) (Real.cosh_pos K).le
