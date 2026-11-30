-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TubeDeepAreaCount_abs_det_restrictScalars_93dabf98981d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:03:08.986252+00:00
-- url     : https://prove2.me/submissions/335cd9c9-c84a-4d5d-b287-fcceb1e8bfc9

import Mathlib
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_74.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StTubeDeepAreaCount
import Definitions.hex_de.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StIsolatedPointsCount
import Definitions.hex_51.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetAreaCompare
import Definitions.hex_2a.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaMultiplicityWeight
import Definitions.hex_68.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PTubeDeepAreaCount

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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.TubeDeepAreaCount
variable {n d : ℕ}
namespace GroundTheory.Heights₂.Heights.TubeDeepAreaCount
theorem _root_.solution {m : ℕ} (L : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ)) :
    |(L.restrictScalars ℝ).det| = ‖L.det‖ ^ 2 := by
  have h : (L.restrictScalars ℝ).det = Complex.normSq L.det := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars, LinearMap.det_restrictScalars,
      Algebra.norm_complex_apply]
  rw [h, abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq]
end GroundTheory.Heights₂.Heights.TubeDeepAreaCount
