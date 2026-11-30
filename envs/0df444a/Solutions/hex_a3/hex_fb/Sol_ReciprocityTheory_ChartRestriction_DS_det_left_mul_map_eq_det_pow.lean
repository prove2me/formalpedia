-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.det_left_mul_map_eq_det_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:44:48.329799+00:00
-- url     : https://prove2.me/submissions/6942fe03-3745-4528-9454-cd81a7cc68a2

import Definitions.hex_fa.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriDens
import Definitions.hex_35.hex_11.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_LeftMulMapEqTransposeConj
import Theorems.hex_06.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_det_right_mul_map_eq_det_pow
import Theorems.hex_06.hex_08.Thm_ReciprocityTheory_ChartRestriction_DS_left_mul_map_eq_transpose_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {N : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (g : Matrix (Fin N) (Fin N) ℂ) :
    LinearMap.det (leftMulLinearMap g) = g.det ^ N := by
  rw [left_mul_map_eq_transpose_conj, LinearMap.det_conj, det_right_mul_map_eq_det_pow, Matrix.det_transpose]
end ReciprocityTheory.ChartRestriction.DS
