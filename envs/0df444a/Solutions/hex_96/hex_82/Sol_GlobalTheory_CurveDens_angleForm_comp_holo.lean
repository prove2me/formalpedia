-- Prove2me | solution 1 for GlobalTheory.CurveDens.angleForm_comp_holo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:13:57.494974+00:00
-- url     : https://prove2.me/submissions/a41ff833-5d99-46a7-8a7a-052a10edc94d

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_82.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtDelApply
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_95.hex_65.Thm_GlobalTheory_dbar_comp_holo
import Theorems.hex_ad.hex_e6.Thm_GlobalTheory_del_comp_holo
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CurveDens GlobalTheory.Cartier
open scoped ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CurveDens
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
namespace GlobalTheory.CurveDens
theorem _root_.solution (n : ℕ) (a a' : E → ℝ) (q : E → ℂ) (ξ z : E) (φ : E → E)
    (hφ : DifferentiableAt ℂ φ z) (ha : DifferentiableAt ℝ a (φ z))
    (ha' : DifferentiableAt ℝ a' (φ z)) (hq : DifferentiableAt ℝ q (φ z))
    (h0 : 0 < a (φ z)) (h0' : 0 < a' (φ z)) :
    angleForm n (fun x => a (φ x)) (fun x => a' (φ x)) (fun x => q (φ x)) ξ z =
      angleForm n a a' q (fderiv ℂ φ z ξ) (φ z) := by
  have hla : DifferentiableAt ℝ (fun y => (Real.log (a y) : ℂ)) (φ z) :=
    Complex.ofRealCLM.differentiableAt.comp _ (ha.log h0.ne')
  have hla' : DifferentiableAt ℝ (fun y => (Real.log (a' y) : ℂ)) (φ z) :=
    Complex.ofRealCLM.differentiableAt.comp _ (ha'.log h0'.ne')
  unfold angleForm
  rw [del_comp_holo (u := q) hq hφ, dbar_comp_holo (u := q) hq hφ,
    del_comp_holo (u := fun y => (Real.log (a' y) : ℂ)) hla' hφ,
    dbar_comp_holo (u := fun y => (Real.log (a y) : ℂ)) hla hφ]
end GlobalTheory.CurveDens
