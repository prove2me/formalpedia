-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TubeDeepAreaCount_eval_phiPoly_iff_425261674644
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:12:56.800046+00:00
-- url     : https://prove2.me/submissions/177f7303-1710-4b8f-a308-90812a105c2b

import Mathlib
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_74.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StTubeDeepAreaCount
import Definitions.hex_de.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StIsolatedPointsCount
import Definitions.hex_51.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetAreaCompare
import Definitions.hex_2a.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaMultiplicityWeight
import Definitions.hex_68.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PTubeDeepAreaCount
import Theorems.hex_f2.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_TubeDeepAreaCount_eval_pullback_e27b43cd9f71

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
theorem _root_.solution (A : Matrix (Fin (d + 1)) (Fin n) ℂ) (P : MvPolynomial (Fin (d + 1)) ℂ)
    (I : Fin d → Fin n) (x : Fin n → ℂ) (z : Fin (d + 1) → ℂ) :
    (∀ k, eval x (phiPoly A P I k) = z k) ↔ vecCons (eval (A *ᵥ x) P) (fun i => x (I i)) = z := by
  rw [funext_iff]
  refine forall_congr' fun k => ?_
  cases k using Fin.cases with
  | zero => simp [phiPoly, eval_pullback]
  | succ i => simp [phiPoly]
end GroundTheory.Heights₂.Heights.TubeDeepAreaCount
