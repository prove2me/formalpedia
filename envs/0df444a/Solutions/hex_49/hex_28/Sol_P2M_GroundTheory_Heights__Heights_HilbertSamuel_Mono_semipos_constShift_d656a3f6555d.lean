-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_semipos_constShift_d656a3f6555d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:27:32.210218+00:00
-- url     : https://prove2.me/submissions/45e8dc8b-e436-4ef0-a65e-63439704be07

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_e3.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLocalRep
import Definitions.hex_68.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsConstantShift
import Definitions.hex_b5.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmAExpand
import Definitions.hex_f3.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqSumMultihomogeneousComponents
import Definitions.hex_94.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmallSectionCountLeOfInjOn
import Theorems.hex_ee.hex_67.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_isOpen_relevant_e3c2334e6856
import Theorems.hex_59.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_constShift_h_602a22c4e417

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.Mono
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.Mono
theorem _root_.solution {P0 P : Ideal (MRing ι)} {A : HermLine ι} (h : IsSemipositiveRel P0 P A) (t : ℝ) :
    IsSemipositiveRel P0 P (HermLine.constShift A t) := by
  have hh : (HermLine.constShift A t).h = fun z => Real.exp (-t) * A.h z := funext (constShift_h A t)
  refine ⟨?_, fun z hz w hw => ?_⟩
  · unfold IsSmoothHerm
    rw [hh]
    exact contDiffOn_const.mul h.1
  · have hev : (fun z => Real.log ((HermLine.constShift A t).h z)) =ᶠ[𝓝 z]
        fun z => -t + Real.log (A.h z) := by
      filter_upwards [isOpen_relevant.mem_nhds hz.1] with z' hz'
      rw [constShift_h, Real.log_mul (Real.exp_pos _).ne' (A.pos z' hz').ne', Real.log_exp]
    have h2 : fderiv ℝ (fderiv ℝ fun z => Real.log ((HermLine.constShift A t).h z)) z =
        fderiv ℝ (fderiv ℝ fun z => Real.log (A.h z)) z := by
      rw [hev.fderiv.fderiv_eq]
      congr 1
      funext x
      exact fderiv_const_add _
    unfold leviForm
    rw [h2]
    exact h.2 z hz w hw
end GroundTheory.Heights₂.Heights.HilbertSamuel.Mono
