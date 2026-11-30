-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceCutChain_deriv_comp_cut_4967f592e14a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:47:39.492764+00:00
-- url     : https://prove2.me/submissions/3869a160-bc67-4678-a8e3-92991f6d2feb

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
theorem _root_.solution (g : ℝ → ℝ) (hg : Differentiable ℝ g) (k : ℕ) :
    deriv (fun r : ℝ => g (2 - r / ((k : ℝ) + 1))) =
      fun r => -((k : ℝ) + 1)⁻¹ * deriv g (2 - r / ((k : ℝ) + 1)) := by
  funext r
  have h1 : HasDerivAt (fun r : ℝ => 2 - r / ((k : ℝ) + 1)) (-(1 / ((k : ℝ) + 1))) r :=
    ((hasDerivAt_id r).div_const ((k : ℝ) + 1)).const_sub 2
  have h2 : HasDerivAt (fun r : ℝ => g (2 - r / ((k : ℝ) + 1)))
      (deriv g (2 - r / ((k : ℝ) + 1)) * (-(1 / ((k : ℝ) + 1)))) r :=
    (hg _).hasDerivAt.comp r h1
  rw [h2.deriv]
  ring
end GroundTheory.Heights₂.Heights.SliceCutChain
