-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TubeDeepAreaCount_differentiableOn_deepMap_cf3963c3aee3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:09:05.174166+00:00
-- url     : https://prove2.me/submissions/5f8b3b34-242d-41e6-bc36-5243cbccf7a2

import Mathlib
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_74.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StTubeDeepAreaCount
import Definitions.hex_de.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StIsolatedPointsCount
import Definitions.hex_51.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetAreaCompare
import Definitions.hex_2a.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaMultiplicityWeight
import Definitions.hex_68.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PTubeDeepAreaCount
import Theorems.hex_c5.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_TubeDeepAreaCount_differentiable_eval_fcd8789ea860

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
    (I : Fin d → Fin n) {U : Set (Fin (d + 1) → ℂ)} (hs : DifferentiableOn ℂ s U) :
    DifferentiableOn ℂ (deepMap P s I) U := by
  refine differentiableOn_pi.2 fun j => ?_
  cases j using Fin.cases with
  | zero => simpa [deepMap] using (differentiable_eval P).differentiableOn
  | succ i => simpa [deepMap] using differentiableOn_pi.1 hs (I i)
end GroundTheory.Heights₂.Heights.TubeDeepAreaCount
