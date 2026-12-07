-- Prove2me | solution 1 for GlobalTheory.ChTwoModel.isCh2Deg_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:00:59.313214+00:00
-- url     : https://prove2.me/submissions/460f380f-02c8-4bc8-9f3e-a3beb25a7eda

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
import Theorems.hex_3d.hex_9d.Thm_GlobalTheory_ArInt_Model_IsConst_isSelfInter
import Theorems.hex_cb.hex_f5.Thm_GlobalTheory_FlagZ_IsHh_isSelfInter
import Theorems.hex_f9.hex_77.Thm_GlobalTheory_HermLB_Isometric_isSelfInter
import Theorems.hex_0e.hex_d4.Thm_GlobalTheory_IsAnalyticGroupChart_log_exp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a9.hex_90.Thm_GlobalTheory_IsGradedMap_shift
import Theorems.hex_b2.hex_71.Thm_GlobalTheory_IsHilbertPoly_shift
import Theorems.hex_94.hex_d0.Thm_GlobalTheory_PPAS_RiemannData_posDef
import Theorems.hex_23.hex_ff.Thm_GlobalTheory_VMetric_firstChernIntegral_eq_degree
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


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
theorem _root_.solution (HC : Published.ArCalc) [IsIntegral X] (hX : IsRegSurf p) {E : X.Modules}
    {h : VMetric p E 1} (H : h.IsCInf) {a : ℝ} (ha : (VMetric.det H).IsSelfInter a) (t : ℝ) :
    (h.scale t).IsCh2Deg (a / 2 - t / 2 * h.first_chern_integral) := by
  have h₁ := HC.2.2.1 k X p 1 hX.toIsArithVar _ a (-t / 2) ha
  have e : ((VMetric.det H).shift (fun _ => -t / 2) fun _ => rfl).Isometric (VMetric.det (H.scale t)) :=
    HermLB.isometric_of_chart (M := VMetric.det (H.scale t)) id (fun _ => le_rfl)
      (fun _ _ _ _ _ => rfl) fun σ c y hy => by
        change -Real.log ((Real.exp t : ℂ) • (h.met σ).G c y).det.re = -Real.log _ + 2 * (-t / 2)
        rw [det_smul, Fintype.card_fin, pow_one, Complex.re_ofReal_mul,
          Real.log_mul (by positivity) (det_re_pos ((h.met σ).posDef c y hy)).ne', Real.log_exp]
        ring
  convert isCh2Deg_rank_one HC hX (H.scale t) (e.isSelfInter hX.toIsArithVar h₁) using 1
  rw [VMetric.firstChernIntegral_eq_degree H]
  push_cast
  ring
end GlobalTheory.ChTwoModel
