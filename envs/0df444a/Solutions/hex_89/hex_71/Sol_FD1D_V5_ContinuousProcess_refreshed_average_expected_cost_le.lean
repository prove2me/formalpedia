-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.refreshed_average_expected_cost_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:26:32.472374+00:00
-- url     : https://prove2.me/submissions/1c3ce3c1-cffe-4f82-9676-126391d1b623

import Definitions.hex_37.hex_68.Def_FD1D_V5_InitialProcess
import Definitions.hex_66.hex_0a.Def_FD1D_V5_CostBounds
import Definitions.hex_42.hex_d4.Def_FD1D_V5_TrajectoryBounds
import Theorems.hex_1a.hex_1b.Thm_FD1D_V5_ContinuousProcess_expected_cost_le_sqrt_expected_squared_cost
import Theorems.hex_9e.hex_aa.Thm_FD1D_V5_ContinuousProcess_trajectoryExpectedSquaredCost_nonneg
import Theorems.hex_84.hex_9f.Thm_FD1D_V5_ContinuousProcess_refreshed_average_expected_squared_cost_rms_le
import Theorems.hex_e9.hex_7d.Thm_FD1D_finite_average_sqrt_le_sqrt_average


set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.ContinuousProcess
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal ProbabilityTheory Topology
variable {L m : ℕ}
namespace FD1D.V5.ContinuousProcess
theorem _root_.solution
    {m T : ℕ} (hm : 1 ≤ m) (hT : m ^ 2 ≤ T) :
    (∑ t ∈ Finset.range T,
        trajectoryExpectedCost
          (L := treeDepth m) (m := m) (parameterA m : ℝ) (by omega)
          (SupplyConfiguration.canonicalFallback (by omega)) t) /
        (T : ℝ) ≤
      (17 / 2) * (parameterA m : ℝ) / (m : ℝ) := by
  have hTpos : 0 < T := by
    have hmpos : 0 < m := by omega
    have : 0 < m ^ 2 := pow_pos hmpos 2
    omega
  calc
    (∑ t ∈ Finset.range T,
        trajectoryExpectedCost
          (L := treeDepth m) (m := m) (parameterA m : ℝ) (by omega)
          (SupplyConfiguration.canonicalFallback (by omega)) t) /
        (T : ℝ) ≤
      (∑ t ∈ Finset.range T,
        Real.sqrt (trajectoryExpectedSquaredCost
          (L := treeDepth m) (m := m) (parameterA m : ℝ) (by omega)
          (SupplyConfiguration.canonicalFallback (by omega)) t)) /
        (T : ℝ) := by
      apply div_le_div_of_nonneg_right
      · exact Finset.sum_le_sum fun t _ht =>
          expected_cost_le_sqrt_expected_squared_cost
            (L := treeDepth m) (m := m) (parameterA m : ℝ) (by omega)
            (SupplyConfiguration.canonicalFallback (by omega)) t
      · positivity
    _ ≤ Real.sqrt
        ((∑ t ∈ Finset.range T,
          trajectoryExpectedSquaredCost
            (L := treeDepth m) (m := m) (parameterA m : ℝ) (by omega)
            (SupplyConfiguration.canonicalFallback (by omega)) t) /
          (T : ℝ)) := by
      apply finite_average_sqrt_le_sqrt_average hTpos
      intro t _ht
      exact trajectoryExpectedSquaredCost_nonneg
        (L := treeDepth m) (m := m) (parameterA m : ℝ) (by omega)
        (SupplyConfiguration.canonicalFallback (by omega)) t
    _ ≤ (17 / 2) * (parameterA m : ℝ) / (m : ℝ) :=
      refreshed_average_expected_squared_cost_rms_le hm hT
end FD1D.V5.ContinuousProcess
