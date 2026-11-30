-- Prove2me | solution 1 for FD1D.V5.limsup_rmsSquaredCostExpectation_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:59:31.585053+00:00
-- url     : https://prove2.me/submissions/50048dec-7f67-4e88-a02d-469d871965ca

import Definitions.hex_13.hex_0a.Def_FD1D_V5_SquaredCost
import Definitions.hex_18.hex_63.Def_FD1D_V5_Parameters
import Definitions.hex_05.hex_2d.Def_FD1D_FiniteConvergence
import Definitions.hex_66.hex_0a.Def_FD1D_V5_CostBounds
import Theorems.hex_01.hex_a0.Thm_FD1D_V5_exists_stationary_rmsSquaredCost_tendsto

set_option autoImplicit true
open FD1D FD1D.V5
noncomputable section
open Filter
open MeasureTheory
open scoped BigOperators Topology
variable {L m : ℕ}
namespace FD1D.V5
theorem _root_.solution
    {m : ℕ} (hm : 1 ≤ m)
    (mu0 : FiniteLaw
      (InventoryState (DyadicNode (treeDepth m)) m)) :
    Filter.limsup (rmsSquaredCostExpectation m hm mu0) atTop ≤
      (17 / 2) * (parameterA m : ℝ) / (m : ℝ) := by
  obtain ⟨pi, _hpi, hconv, hbound⟩ :=
    exists_stationary_rmsSquaredCost_tendsto hm mu0
  rw [hconv.limsup_eq]
  exact hbound
end FD1D.V5
