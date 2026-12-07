-- Prove2me | solution 2 for ReciprocityTheory.L2DbarEstimates.chartSlice_symm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:41:53.208873+00:00
-- url     : https://prove2.me/submissions/ad24a461-1a7d-4835-bfb5-7cc6e4e39acf

import Definitions.hex_68.hex_e9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_MeasurableSetImageOfIsLocalHomeomorph
import Definitions.hex_d2.hex_fd.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_TsupportDbSubset
import Definitions.hex_ac.hex_b2.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_IsLocalHomeomorphCompFst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates
open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal
noncomputable section
theorem solution {M : Type*} [TopologicalSpace M] {n : ℕ}
    (e : OpenPartialHomeomorph M (V n)) {p : ℕ} (i : Fin p) (y : V n) :
    (chartSlice e i).symm y = (e.symm y, i) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
