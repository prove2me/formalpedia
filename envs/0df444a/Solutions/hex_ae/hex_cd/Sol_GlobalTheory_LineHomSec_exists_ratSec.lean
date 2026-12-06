-- Prove2me | solution 1 for GlobalTheory.LineHomSec.exists_ratSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:27:04.159333+00:00
-- url     : https://prove2.me/submissions/7b38adc1-daa1-43c8-8fe3-bf6a588d60b1

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_ec.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatSecDetDualTensorSupport
import Theorems.hex_ae.hex_1b.Thm_GlobalTheory_LineHomSec_genericPoint_mem
import Theorems.hex_b5.hex_a1.Thm_GlobalTheory_LineHomSec_vanishesAt
import Theorems.hex_f4.hex_cd.Thm_GlobalTheory_LineHomSec_form_app
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d2.hex_c1.Thm_GlobalTheory_Cartier_logNorm_ratOfSec
import Theorems.hex_fe.hex_50.Thm_GlobalTheory_Cartier_notMem_supp_divOfSec
import Theorems.hex_09.hex_a6.Thm_GlobalTheory_Cartier_offSupp_divOfSec
import Theorems.hex_3b.hex_c9.Thm_GlobalTheory_CurveDens_IsCosSq_symm
import Theorems.hex_f3.hex_57.Thm_GlobalTheory_CurveDens_IsDens_congr
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_95.hex_0f.Thm_GlobalTheory_IsAnalyticGroupChart_exp_log
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_82.hex_db.Thm_GlobalTheory_Met_form_frame
import Theorems.hex_94.hex_d0.Thm_GlobalTheory_PPAS_RiemannData_posDef
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_d4.hex_a1.Thm_GlobalTheory_VB_IsFrame_isVB
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_Weight_IsConj_tens
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_9f.hex_8f.Thm_GlobalTheory_Weight_nsq_eq
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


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
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LineHomSec
variable {X : Scheme.{0}} {F Q : X.Modules} {U V W : X.Opens}
variable (s : F ⟶ Q)
variable {k : Type} [CommRing k] {p : X ⟶ Sp k} {σ : k →+* ℂ}
namespace GlobalTheory.LineHomSec
theorem _root_.solution : ∀ (k : Type) [CommRing k] (X : Scheme.{0}) (p : X ⟶ Sp k) [IsIntegral X] (F Q : X.Modules) (g' : VMetric p F 1) (g : VMetric p Q 1) (H' : g'.IsCInf) (H : g.IsCInf) (s : F ⟶ Q), s ≠ 0 → ∃ (r : ((VMetric.det H').dual.tens (VMetric.det H)).B.ι → X.functionFieldˣ) (hr : IsRatSec ((VMetric.det H').dual.tens (VMetric.det H)).B r), (∀ z ∈ (((VMetric.det H').dual.tens (VMetric.det H)).div hr).supp, VanishesAt s z) ∧ ∀ σ : k →+* ℂ, ∀ y ∈ offSupp p σ (((VMetric.det H').dual.tens (VMetric.det H)).div hr), ∀ (U : X.Opens) (t : Γ(F, U)), IsFrame (fun _ : Fin 1 => t) → y ∈ ptsIn p σ U → 0 < ((g.met σ).form (s.app U t) (s.app U t) y).re ∧ logNorm (((VMetric.det H').dual.tens (VMetric.det H)).φ σ) r y = Real.log (((g.met σ).form (s.app U t) (s.app U t) y).re / ((g'.met σ).form t t y).re) / 2 := by
  intro k _ X p _ F Q g' g H' H s hs
  have hξ := genericPoint_mem s g'.isVB g.isVB hs
  let M := (VMetric.det H').dual.tens (VMetric.det H)
  let u : M.B.Sec := sec s
  refine ⟨ratOfSec u hξ, isRatSec_ratOfSec u hξ,
    fun z hz => vanishesAt s g'.isVB fun h => notMem_supp_divOfSec.2 h hz, ?_⟩
  intro σ y hy U t ht hU
  have hy' : y ∈ ptsIn p σ (nonzeroLocus u) := (offSupp_divOfSec (hL := M.isLB) (hs := hξ)).le hy
  let c' : Chart F 1 := ⟨_, _, ht⟩
  let c := g.isVB.pick y
  have hc : y ∈ ptsIn p σ c.U := g.isVB.mem_pick y
  have hi : y ∈ ptsIn p σ (M.B.U (c', c)) := mem_ptsIn_inf.2 ⟨hU, hc⟩
  have h0 : ev p σ _ (coef s c' c) y ≠ 0 := (secVal_ne_zero_iff u hi).2 hy'
  have hG := det_re_pos ((g.met σ).posDef c y hc)
  have hG' := det_re_pos ((g'.met σ).posDef c' y hU)
  have e : ((g.met σ).form (s.app U t) (s.app U t) y).re = _ := form_app s (g.met σ) c' c hU hc
  have e' : (g'.met σ).form t t y = ((g'.met σ).G c' y).det :=
    ((g'.met σ).form_frame c' hU 0 0).trans (Matrix.det_fin_one _).symm
  refine ⟨e ▸ by positivity, ?_⟩
  refine (logNorm_ratOfSec (s := u) (hs := hξ) (M.φ σ) hy').trans ?_
  rw [(M.φ σ).nsq_eq (secVal_mem u) hi, e, e']
  congr 2
  change ‖ev p σ _ (coef s c' c) y‖ ^ 2 * Real.exp (-(-(-Real.log ((g'.met σ).G c' y).det.re) +
    -Real.log ((g.met σ).G c y).det.re)) = _
  rw [neg_neg, ← sub_eq_add_neg, neg_sub, Real.exp_sub, Real.exp_log hG, Real.exp_log hG', mul_div_assoc]
end GlobalTheory.LineHomSec
