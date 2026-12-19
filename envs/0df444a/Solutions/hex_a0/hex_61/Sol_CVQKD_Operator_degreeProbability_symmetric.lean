-- Prove2me | solution 1 for CVQKD.Operator.degreeProbability_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:17:07.346969+00:00
-- url     : https://prove2.me/submissions/5efba6d4-a2f6-4ea8-9453-fc26ad461d36

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_ce.hex_0b.Def_CVQKD_Operator_RadialCoordinates
import Definitions.hex_91.hex_a6.Def_CVQKD_Operator_RadialSpectrum

noncomputable section

set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Matrix
open scoped BigOperators ENNReal ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem solution (n k : ℕ) (x y : ℝ) :
    Gaussian.degreeProbability n k x y = Gaussian.degreeProbability n k y x := by
  unfold Gaussian.degreeProbability
  rw [mul_comm ((1-x)^n) ((1-y)^n)]
  congr 1
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j ≤ k := by simpa using Finset.mem_range.mp hj
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hjk]
  ring
