-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.limsup_trajectoryRMSCostFromState_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:38:40.248236+00:00
-- url     : https://prove2.me/submissions/c8be4000-9385-4b25-a421-3b8a4fe10083

import Definitions.hex_37.hex_68.Def_FD1D_V5_InitialProcess
import Definitions.hex_66.hex_0a.Def_FD1D_V5_CostBounds
import Definitions.hex_42.hex_d4.Def_FD1D_V5_TrajectoryBounds
import Theorems.hex_05.hex_d3.Thm_FD1D_V5_ContinuousProcess_trajectoryRMSCostFromState_le_envelope
import Theorems.hex_01.hex_a0.Thm_FD1D_V5_exists_stationary_rmsSquaredCost_tendsto


set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.ContinuousProcess
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal ProbabilityTheory Topology
variable {L m : ℕ}
namespace FD1D.V5.ContinuousProcess
theorem _root_.solution
    {m : ℕ} (hm : 1 ≤ m) (s₀ : SpatialState m) :
    Filter.limsup (trajectoryRMSCostFromState m hm s₀) atTop ≤
      (17 / 2) * (parameterA m : ℝ) / (m : ℝ) := by
  let mu0 := FiniteLaw.dirac (spatialCount (treeDepth m) s₀)
  obtain ⟨pi, _hpi, hconv, hstationary⟩ :=
    exists_stationary_rmsSquaredCost_tendsto hm mu0
  have hx_cobounded :
      atTop.IsCoboundedUnder (· ≤ ·)
        (trajectoryRMSCostFromState m hm s₀) :=
    Filter.isCoboundedUnder_le_of_le atTop
      (fun _ => Real.sqrt_nonneg _)
  have hy_bounded :
      atTop.IsBoundedUnder (· ≤ ·)
        (rmsSquaredCostExpectation m hm mu0) :=
    hconv.isBoundedUnder_le
  calc
    Filter.limsup (trajectoryRMSCostFromState m hm s₀) atTop ≤
        Filter.limsup (rmsSquaredCostExpectation m hm mu0) atTop :=
      Filter.limsup_le_limsup
        (Filter.Eventually.of_forall
          (trajectoryRMSCostFromState_le_envelope hm s₀))
        hx_cobounded hy_bounded
    _ = Real.sqrt (pi.expect (parameterizedSquaredCostEnvelope m)) :=
      hconv.limsup_eq
    _ ≤ (17 / 2) * (parameterA m : ℝ) / (m : ℝ) :=
      hstationary
end FD1D.V5.ContinuousProcess
