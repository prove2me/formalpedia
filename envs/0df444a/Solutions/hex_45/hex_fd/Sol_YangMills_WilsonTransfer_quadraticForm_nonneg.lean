-- Prove2me | solution 1 for YangMills.WilsonTransfer.quadraticForm_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T10:20:58.11939+00:00
-- url     : https://prove2.me/submissions/fc2e312b-108e-4615-851a-aed1cedd9ab0

import Definitions.hex_23.hex_eb.Def_NormalizedFiniteTransfer_Defs
open scoped BigOperators ComplexConjugate ComplexOrder
open Filter Topology Set MeasureTheory
open YangMills.WilsonTransfer

theorem solution {q : ℝ} (hq : 0 ≤ q) (x : Fin 2 → ℝ) :
    0 ≤ quadraticForm q x := by
  rw [quadraticForm]
  exact mul_nonneg (by norm_num)
    (add_nonneg (sq_nonneg _) (mul_nonneg hq (sq_nonneg _)))
