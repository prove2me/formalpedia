-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TubeDeepAreaCount_measurable_deepMap_9d96a2b44e3b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:03:18.830622+00:00
-- url     : https://prove2.me/submissions/efdaab65-e730-4de6-bc4a-efd1cf96db3d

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
theorem _root_.solution (P : MvPolynomial (Fin (d + 1)) ℂ) {s : (Fin (d + 1) → ℂ) → Fin n → ℂ}
    (I : Fin d → Fin n) (hs : Measurable s) : Measurable (deepMap P s I) := by
  refine measurable_pi_lambda _ fun j => ?_
  cases j using Fin.cases with
  | zero => simpa [deepMap] using (MvPolynomial.continuous_eval P).measurable
  | succ i =>
    simp only [deepMap, Matrix.cons_val_succ]
    exact (measurable_pi_apply (I i)).comp hs
end GroundTheory.Heights₂.Heights.TubeDeepAreaCount
