-- Prove2me | solution 1 for GlobalTheory.PullPull.pull_comp_eq_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:14:48.057516+00:00
-- url     : https://prove2.me/submissions/81c11205-ec90-4bd9-a14c-1df9a7a1cc64

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_1f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClsDivPullEqVPull
import Definitions.hex_c1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsometryPullIdComp
import Theorems.hex_dc.hex_50.Thm_GlobalTheory_PullPull_pullbackComp_hom_app
import Theorems.hex_89.hex_73.Thm_GlobalTheory_PullPull_eq_map_of_frames
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_82.hex_db.Thm_GlobalTheory_Met_form_frame
import Theorems.hex_39.hex_14.Thm_GlobalTheory_Met_form_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_d9.hex_02.Thm_GlobalTheory_Points_PtsOver_map_map
import Theorems.hex_0a.hex_bf.Thm_GlobalTheory_QCoh_res_pullbackSections
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_06.hex_d2.Thm_GlobalTheory_SiegelNormalForm_form_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_d4.hex_a1.Thm_GlobalTheory_VB_IsFrame_isVB
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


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
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory.QCoh (pullbackSections res_pullbackSections)
open GlobalTheory.Twist (resM app_resM)
open GlobalTheory GlobalTheory.PullPull
variable {k : Type} [CommRing k] {X Y Z : Scheme.{0}} {p : X ⟶ Sp k} {σ : k →+* ℂ}
  {E E' : X.Modules} {r : ℕ}
namespace GlobalTheory.PullPull
theorem _root_.solution (h : Met p σ E r) {q : Y ⟶ Sp k} {t : Z ⟶ Sp k} (π : Y ⟶ X) (τ : Z ⟶ Y)
    (hπ : π ≫ p = q) (hτ : τ ≫ q = t) (e : (τ ≫ π) ≫ p = t) :
    h.pull (τ ≫ π) e =
      ((h.pull π hπ).pull τ hτ).map ((Scheme.Modules.pullbackComp τ π).app E) := by
  refine eq_map_of_frames _ fun z => ?_
  obtain ⟨c, hc⟩ : ∃ c : Chart E r, PtsOver.map (τ ≫ π) e _ z ∈ ptsIn p σ c.U :=
    ⟨_, h.isVB.mem_pick _⟩
  have hc' : PtsOver.map π hπ _ (PtsOver.map τ hτ _ z) ∈ ptsIn p σ c.U := by
    rw [PtsOver.map_map]; exact hc
  refine ⟨Chart.pull (Chart.pull c h.isVB π) (h.pull π hπ).isVB τ, hc', ?_⟩
  have g₁ := (h.pull π hπ).pull_G τ hτ (Chart.pull c h.isVB π) hc'
  have g₂ := h.pull_G π hπ c hc'
  have g₃ : h.G c (PtsOver.map π hπ _ (PtsOver.map τ hτ _ z)) =
      h.G c (PtsOver.map (τ ≫ π) e _ z) := congrArg _ (PtsOver.map_map _ _ _ _ _ _)
  refine Eq.trans ?_ (g₁.trans (g₂.trans g₃)).symm
  have hT : τ ⁻¹ᵁ π ⁻¹ᵁ c.U ≤ (τ ≫ π) ⁻¹ᵁ c.U := fun _ h => h
  have f (a : Fin r) : (Chart.map (Chart.pull (Chart.pull c h.isVB π) (h.pull π hπ).isVB τ)
      ((Scheme.Modules.pullbackComp τ π).app E)).e a =
      pullbackSections (τ ≫ π) E hT (c.e a) :=
    pullbackComp_hom_app τ π E le_rfl le_rfl hT _
  refine Matrix.ext fun a b => ?_
  refine ((h.pull (τ ≫ π) e).form_frame (Chart.map (Chart.pull (Chart.pull c h.isVB π)
    (h.pull π hπ).isVB τ) ((Scheme.Modules.pullbackComp τ π).app E)) hc a b).symm.trans ?_
  refine Eq.trans ?_ (h.form_frame c hc a b)
  refine Eq.trans (congrArg₂ (fun s t => (h.pull (τ ≫ π) e).form s t z) (f a) (f b)) ?_
  exact h.form_pull (τ ≫ π) e _ _ hT hc
end GlobalTheory.PullPull
