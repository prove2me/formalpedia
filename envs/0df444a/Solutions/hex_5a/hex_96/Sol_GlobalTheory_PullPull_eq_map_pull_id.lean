-- Prove2me | solution 1 for GlobalTheory.PullPull.eq_map_pull_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:14:44.435489+00:00
-- url     : https://prove2.me/submissions/ea24d79b-53e8-455a-9f79-02840891315c

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_1f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClsDivPullEqVPull
import Definitions.hex_c1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsometryPullIdComp
import Theorems.hex_8c.hex_5c.Thm_GlobalTheory_PullPull_pullbackId_hom_app
import Theorems.hex_89.hex_73.Thm_GlobalTheory_PullPull_eq_map_of_frames
import Theorems.hex_19.hex_8f.Thm_GlobalTheory_Conormal_map_id
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_82.hex_db.Thm_GlobalTheory_Met_form_frame
import Theorems.hex_70.hex_56.Thm_GlobalTheory_Met_form_resM
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_0a.hex_bf.Thm_GlobalTheory_QCoh_res_pullbackSections
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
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
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_id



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
theorem _root_.solution (h : Met p σ E r) :
    h = (h.pull (𝟙 X) (Category.id_comp p)).map ((Scheme.Modules.pullbackId X).app E) := by
  refine eq_map_of_frames _ fun y => ?_
  obtain ⟨c, hc⟩ : ∃ c : Chart E r, PtsOver.map (𝟙 X) (Category.id_comp p) _ y ∈ ptsIn p σ c.U :=
    ⟨_, h.isVB.mem_pick _⟩
  refine ⟨Chart.pull c h.isVB (𝟙 X), hc, ?_⟩
  rw [h.pull_G _ _ _ hc, PtsOver.map_id]
  rw [PtsOver.map_id] at hc
  have hl : (𝟙 X) ⁻¹ᵁ c.U ≤ c.U := fun _ h => h
  have e (a : Fin r) : (Chart.map (Chart.pull c h.isVB (𝟙 X))
      ((Scheme.Modules.pullbackId X).app E)).e a = resM E hl (c.e a) :=
    pullbackId_hom_app E _ hl _
  ext a b
  rw [← h.form_frame (Chart.map (Chart.pull c h.isVB (𝟙 X))
    ((Scheme.Modules.pullbackId X).app E)) hc a b, ← h.form_frame c hc a b, e, e]
  exact h.form_resM _ _ hl hc
end GlobalTheory.PullPull
