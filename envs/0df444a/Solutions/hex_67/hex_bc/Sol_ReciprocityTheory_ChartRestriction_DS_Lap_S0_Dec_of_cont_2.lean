-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.Lap.S0.Dec.of_cont
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:46:10.471762+00:00
-- url     : https://prove2.me/submissions/6d648480-b7fa-4f48-b0f4-b9f79c9f95c0

import Mathlib
import Definitions.hex_60.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_HpkMulVecMulVec
import Definitions.hex_ae.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_OneLeGN
import Definitions.hex_a8.hex_0c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ProductBoundOfFactorBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.Dec
open Formalism.QuantumDeterminants
theorem solution (k r : ℕ) : Continuous (fun g : Mt k r => (Matrix.of g : Mat k r)) := by
  try intros
  first | fun_prop | continuity | measurability | simp | simp_all
