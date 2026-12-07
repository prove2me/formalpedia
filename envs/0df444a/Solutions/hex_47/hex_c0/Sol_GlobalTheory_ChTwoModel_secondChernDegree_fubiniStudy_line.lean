-- Prove2me | solution 1 for GlobalTheory.ChTwoModel.secondChernDegree_fubiniStudy_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:01:01.060324+00:00
-- url     : https://prove2.me/submissions/9e4f2226-55b3-4e25-a3bd-e060783ef010

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_fc.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcMeasUniv
import Definitions.hex_82.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMetricIsometricOfIsometry
import Definitions.hex_ce.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedMetricPullbackIsometric
import Definitions.hex_f3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBcFiniteOfIso
import Definitions.hex_c1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsometryPullIdComp
import Definitions.hex_e2.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondChernDegreeFubiniStudyLine
import Theorems.hex_d3.hex_32.Thm_GlobalTheory_ChTwoModel_isCh2Deg_rank_one
import Theorems.hex_fa.hex_15.Thm_GlobalTheory_ChTwoModel_isometric_det_ofLB
import Theorems.hex_3d.hex_9d.Thm_GlobalTheory_ArInt_Model_IsConst_isSelfInter
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_cb.hex_f5.Thm_GlobalTheory_FlagZ_IsHh_isSelfInter
import Theorems.hex_f9.hex_77.Thm_GlobalTheory_HermLB_Isometric_isSelfInter
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_08.hex_48.Thm_GlobalTheory_TautFlag_selfInter
import Theorems.hex_66.hex_53.Thm_GlobalTheory_VMetric_IsCh2Deg_ch2Deg_eq
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame
open GlobalTheory GlobalTheory.ChTwoModel
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} {σ : k →+* ℂ}
namespace GlobalTheory.ChTwoModel
theorem _root_.solution (HC : Published.ArCalc) :
    haveI := ProjSpace.isRegSurf_line.isIntegral
    (HermVB.ofLB (ProjSpace.hermitianTwistingSheaf ℤ 1)).h.IsCh2Deg (1 / 4) ∧
      (HermVB.ofLB (ProjSpace.hermitianTwistingSheaf ℤ 1)).ch2Deg = 1 / 4 := by
  haveI := ProjSpace.isRegSurf_line.isIntegral
  have h := isCh2Deg_rank_one HC ProjSpace.isRegSurf_line (VMetric.isCInf_ofLB (ProjSpace.hermitianTwistingSheaf ℤ 1))
    ((isometric_det_ofLB _).isSelfInter ProjSpace.isRegSurf_line.toIsArithVar (TautFlag.selfInter HC).1)
  rw [show (1 / 2 / 2 : ℝ) = 1 / 4 by norm_num] at h
  exact ⟨h, h.ch2Deg_eq⟩
end GlobalTheory.ChTwoModel
