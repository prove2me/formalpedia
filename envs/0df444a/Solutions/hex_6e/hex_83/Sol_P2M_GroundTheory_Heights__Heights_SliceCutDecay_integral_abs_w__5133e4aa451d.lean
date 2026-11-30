-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceCutDecay_integral_abs_w__5133e4aa451d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:14:03.120633+00:00
-- url     : https://prove2.me/submissions/c14f697a-1572-46e3-a41e-607a4844568f

import Mathlib
import Definitions.hex_fd.hex_f6.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutDecay
import Definitions.hex_04.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StMaDensChain
import Definitions.hex_cc.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceLevelSet
import Definitions.hex_0c.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceMassFinite
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_d9.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PMaDensLeibniz
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_c4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffGradient
import Definitions.hex_b5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StokesOffDiscriminantWindow
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_7e.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceCutDecay
import Theorems.hex_5f.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_SliceCutDecay_integral_comp_aff_776c5b4f41af
import Theorems.hex_9e.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_SliceCutDecay_w__eq_dbcd53956c1f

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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceCutDecay
namespace GroundTheory.Heights₂.Heights.SliceCutDecay
theorem _root_.solution {c : ℝ} (hc : 0 < c) :
    ∫ u, |w₂ c u| = (∫ w, |deriv (deriv Real.smoothTransition) w|) / c := by
  have : ∀ u, |w₂ c u| = (1 / c) ^ 2 * |deriv (deriv Real.smoothTransition) (2 - u / c)| := by
    intro u
    rw [w₂_eq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / c) ^ 2)]
  simp_rw [this]
  rw [integral_const_mul, integral_comp_aff (fun w => |deriv (deriv Real.smoothTransition) w|) hc]
  field_simp
end GroundTheory.Heights₂.Heights.SliceCutDecay
