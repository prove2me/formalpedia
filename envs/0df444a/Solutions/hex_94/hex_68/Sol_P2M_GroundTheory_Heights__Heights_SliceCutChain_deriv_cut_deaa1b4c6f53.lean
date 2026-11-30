-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceCutChain_deriv_cut_deaa1b4c6f53
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:58:39.223813+00:00
-- url     : https://prove2.me/submissions/4e3b7f31-53f8-4776-9ccd-25f5f5ad75ee

import Mathlib
import Definitions.hex_a1.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutChain
import Definitions.hex_85.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartMassCompact
import Definitions.hex_19.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffBoundaryBound
import Definitions.hex_c4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffGradient
import Definitions.hex_ab.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PHessCCompPluri
import Definitions.hex_07.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLogLogCutHessDeriv
import Definitions.hex_17.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFibreBound
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_59.hex_aa.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PartsPiola
import Definitions.hex_46.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceCutChain
import Theorems.hex_85.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_SliceCutChain_deriv_comp_cut_4967f592e14a
import Theorems.hex_2b.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_SliceCut_contDiff_7cec4fd39f55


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
open GroundTheory.Heights₂.Heights.SliceCutChain
namespace GroundTheory.Heights₂.Heights.SliceCutChain
theorem _root_.solution (k : ℕ) (r : ℝ) :
    deriv (fun r : ℝ => Real.smoothTransition (2 - r / ((k : ℝ) + 1))) r =
        -((k : ℝ) + 1)⁻¹ * deriv Real.smoothTransition (2 - r / ((k : ℝ) + 1)) ∧
      deriv (deriv fun r : ℝ => Real.smoothTransition (2 - r / ((k : ℝ) + 1))) r =
        ((k : ℝ) + 1)⁻¹ ^ 2 * deriv (deriv Real.smoothTransition) (2 - r / ((k : ℝ) + 1)) := by
  have hsm : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨hd0, h1⟩ := contDiff_infty_iff_deriv.1 hsm
  have hd1 : Differentiable ℝ (deriv Real.smoothTransition) := h1.differentiable (by simp)
  refine ⟨congrFun (deriv_comp_cut _ hd0 k) r, ?_⟩
  rw [deriv_comp_cut _ hd0 k]
  have hdiff : DifferentiableAt ℝ (fun r : ℝ => deriv Real.smoothTransition (2 - r / ((k : ℝ) + 1))) r :=
    (hd1 _).comp r ((differentiableAt_id.div_const _).const_sub 2)
  rw [deriv_const_mul _ hdiff, congrFun (deriv_comp_cut _ hd1 k) r]
  ring
end GroundTheory.Heights₂.Heights.SliceCutChain
