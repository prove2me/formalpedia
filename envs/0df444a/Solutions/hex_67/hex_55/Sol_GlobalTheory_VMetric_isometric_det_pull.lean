-- Prove2me | solution 1 for GlobalTheory.VMetric.isometric_det_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:13:11.963014+00:00
-- url     : https://prove2.me/submissions/346c8b3b-5ae9-4a5e-a661-90abdeb8b1e8

import Mathlib
import Definitions.hex_92.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcDensEqOfGram
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_ce.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedMetricPullbackIsometric
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_d4.hex_a1.Thm_GlobalTheory_VB_IsFrame_isVB
import Theorems.hex_1d.hex_dc.Thm_GlobalTheory_VB_IsFrame_val_detUnit_pullback
import Theorems.hex_97.hex_c0.Thm_GlobalTheory_VB_IsVB_isQuasicoherent
import Theorems.hex_6b.hex_19.Thm_GlobalTheory_VB_Sub_isQuasicoherent
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_db.hex_a6.Thm_P2M_GlobalTheory_Weight_pull___11e08d8efad4
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_f6.hex_32.Thm_ReciprocityTheory_L2DbarEstimates_exists_chart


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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ChartGlue GlobalTheory.CechPic
open GlobalTheory.QCoh (pullbackSections)
open GlobalTheory.VBExt (AdaptedChart)
open GlobalTheory
open GlobalTheory.VMetric
variable {k : Type} [CommRing k] {X Y : Scheme.{0}} {p : X ⟶ Sp k} {q : Y ⟶ Sp k}
  {E E' : X.Modules} {r : ℕ}
namespace GlobalTheory.VMetric
theorem _root_.solution {h : VMetric p E r} (H : h.IsCInf) (π : Y ⟶ X) (hπ : π ≫ p = q) :
    (det (H.pull π hπ)).Isometric ((det H).pull π hπ) := by
  have := h.isVB.isQuasicoherent
  refine HermLB.isometric_of_local (L := det (H.pull π hπ)) (M := (det H).pull π hπ)
    (fun c : Chart E r => π ⁻¹ᵁ c.U) (fun x => ?_) (fun c _ => c) (fun c => c.pull h.isVB π)
    (fun _ _ h => mem_pull.2 h) (fun _ => le_rfl) (fun _ => 1) (fun x c c' hc hc' => ?_)
    fun σ c y hy => ?_
  · exact exists_chart h.isVB.isLB_det (π x)
  · have e₁ := gm_pull_g (VB.det E r) π (𝟙 Y) x (fun _ => c) (fun _ => c') (mem_pull.2 hc)
      (mem_pull.2 hc')
    have e₂ := gm_pull (𝟙 Y) π x (c.U ⊓ c'.U) ⟨hc, hc'⟩ ((VB.det E r).g c c')
    have e₃ : (VB.det _ r).g (c.pull h.isVB π) (c'.pull h.isVB π) =
        pullU π (c.U ⊓ c'.U) ((VB.det E r).g c c') := by
      refine Units.ext ((IsFrame.val_detUnit_pullback c.isFrame c'.isFrame π inf_le_left
        inf_le_right (T := π ⁻¹ᵁ (c.U ⊓ c'.U)) le_rfl).trans ?_)
      rw [Scheme.Hom.appLE_eq_app]
      rfl
    have e₄ := e₁.trans (e₂.symm.trans (congrArg (gm (𝟙 Y) x _) e₃.symm))
    rw [map_one, map_one, mul_one]
    exact (mul_inv_eq_one.2 e₄).symm
  · rw [logSq_one hy, add_zero]
    refine (((det H).φ σ).pull_φ π hπ _ y).trans ?_
    exact congrArg (fun M : Matrix (Fin r) (Fin r) ℂ => -Real.log M.det.re)
      ((h.met σ).pull_G π hπ c hy).symm
end GlobalTheory.VMetric
