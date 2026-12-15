-- Prove2me | solution 1 for YangMills.VacuumTransfer.observe_tendsto_zero
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T01:58:22.466093+00:00
-- url     : https://prove2.me/submissions/263dd284-91c0-408f-92a7-34cdfff6cbe6

import Definitions.hex_fc.hex_fb.Def_YangMillsTransferCore_Defs
import Theorems.hex_87.hex_b9.Thm_YangMills_VacuumTransfer_norm_observe_le
import Mathlib
open scoped ComplexConjugate BigOperators
open Filter Topology
open YangMills
open YangMills.VacuumTransfer


theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : VacuumTransfer H) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hgap : ∀ x, ‖V.T (V.Q x)‖ ≤ r * ‖V.Q x‖) (x : H) :
    Tendsto (V.observe x) atTop (𝓝 0) := by
  apply squeeze_zero_norm (V.norm_observe_le hr0 hgap · x)
  rw [← zero_mul (‖V.Q x‖ * ‖V.Q x‖)]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1 |>.mul_const _
