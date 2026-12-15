-- Prove2me | solution 1 for YangMills.iterate_physical_units
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T02:02:42.624219+00:00
-- url     : https://prove2.me/submissions/bc541932-bb94-4de3-b85c-181ee206fad7

import Definitions.hex_fc.hex_fb.Def_YangMillsTransferCore_Defs
import Mathlib
open scoped ComplexConjugate BigOperators
open Filter Topology
open YangMills
open YangMills.VacuumTransfer


namespace YangMills

lemma pow_eq_exp_gap {r : ℝ} (hr0 : 0 < r) (n : ℕ) :
    r ^ n = Real.exp (-gapOfContraction r * n) := by
  have h : -gapOfContraction r * (n : ℝ) = Real.log r * (n : ℝ) := by
    unfold gapOfContraction
    ring
  rw [h, mul_comm (Real.log r) (n : ℝ), Real.exp_nat_mul, Real.exp_log hr0]

end YangMills

theorem solution {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (n : ℕ) :
    r ^ n = Real.exp (-(gapOfContraction r / a) * (a * n)) := by
  rw [pow_eq_exp_gap hr]
  congr 1
  field_simp
