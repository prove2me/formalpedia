-- Prove2me | solution 2 for ReciprocityTheory.L2DbarEstimates.F.continuous_two_form_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:07:29.767499+00:00
-- url     : https://prove2.me/submissions/c7ffba50-b7b7-4a49-a056-cfca29b14f09

import Definitions.hex_4d.hex_e2.Def_ReciprocityTheory_L2DbarEstimates_Localization_UnweightBackStatement
import Definitions.hex_83.hex_f9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_Imports
import Definitions.hex_52.hex_aa.Def_ReciprocityTheory_L2DbarEstimates_Localization_LocalizeA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.F
open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace ComplexConjugate ContDiff
noncomputable section
theorem solution (n : ℕ) : Continuous (sq2 n) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold sq2; first | fun_prop | continuity | measurability | simp_all | aesop)
