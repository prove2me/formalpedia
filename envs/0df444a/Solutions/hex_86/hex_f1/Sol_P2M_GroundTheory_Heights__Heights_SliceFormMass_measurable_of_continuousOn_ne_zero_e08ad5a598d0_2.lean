-- Prove2me | solution 2 for P2M_GroundTheory_Heights__Heights_SliceFormMass_measurable_of_continuousOn_ne_zero_e08ad5a598d0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:28:58.332151+00:00
-- url     : https://prove2.me/submissions/40d07b26-2598-4472-8bb1-cef0786883b6

import Mathlib
import Definitions.hex_76.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormMass
import Definitions.hex_44.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceIdeal
import Definitions.hex_0c.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceMassFinite
import Definitions.hex_b5.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetFormCompare
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_c4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffGradient
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_2c.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceFormMass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Matrix ComplexSets
open scoped ContDiff
open GroundTheory.Heights₂.Heights.SliceFormMass
theorem solution {n : ℕ} {f : (Fin n → ℂ) → ℝ}
    (hfc : ContinuousOn f {x | x ≠ 0}) : Measurable f := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
