-- Prove2me | solution 1 for GlobalTheory.LineQuot.rel_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:01:23.647684+00:00
-- url     : https://prove2.me/submissions/6c85a0a9-5c97-439b-885a-547183e715c2

import Mathlib
import Definitions.hex_ed.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmpNaturality
import Definitions.hex_d1.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRelationPullback
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_96.hex_ca.Thm_GlobalTheory_ProjSpace_resG_pullRatio
import Theorems.hex_7e.hex_c0.Thm_GlobalTheory_QCoh_pullbackSections_smul
import Theorems.hex_25.hex_79.Thm_GlobalTheory_QCoh_pullback_map_app_pullbackSections
import Theorems.hex_db.hex_65.Thm_GlobalTheory_Retract_exists_affine
import Theorems.hex_5d.hex_0c.Thm_GlobalTheory_SS_Model_le_refl
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover
import Theorems.hex_eb.hex_cc.Thm_GlobalTheory_VB_IsVB_exists_affine
import Theorems.hex_97.hex_c0.Thm_GlobalTheory_VB_IsVB_isQuasicoherent
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_6b.hex_19.Thm_GlobalTheory_VB_Sub_isQuasicoherent
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LineQuot
set_option autoImplicit false
noncomputable section
open GlobalTheory.Twist (resM resM_resM resM_smul app_resM sec_ext_of_cover)
open GlobalTheory GlobalTheory.LineQuot
namespace GlobalTheory.LineQuot
theorem _root_.solution : ∀ (k : Type) [CommRing k] (N : ℕ) (S T : Scheme.{0}) (g : S ⟶ T) (L Q : T.Modules)
    (s : Fin (N + 1) → (L ⟶ Q)) (φ : T ⟶ PSpace k N), IsVB L 1 → IsVB Q 1 → Rel φ s →
    Rel (g ≫ φ) fun j => (Scheme.Modules.pullback g).map (s j) := by
  intro k _ N S T g L Q s φ hL _ hs i j W hW t
  haveI := hL.isQuasicoherent
  beta_reduce
  set A := (Scheme.Modules.pullback g).map (s j)
  set B := (Scheme.Modules.pullback g).map (s i)

  have hsmul : ∀ (U : S.Opens) (hU : U ≤ (g ≫ φ) ⁻¹ᵁ ProjSpace.chart k N i) (c : Γ(S, U))
      (u : Γ((Scheme.Modules.pullback g).obj L, U)),
      A.app U u = ProjSpace.pullRatio (g ≫ φ) U i hU j • B.app U u →
      A.app U (c • u) = ProjSpace.pullRatio (g ≫ φ) U i hU j • B.app U (c • u) := by
    intro U hU c u h
    rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul, h, smul_smul, smul_smul, mul_comm]
  have hW' : W ≤ g ⁻¹ᵁ (φ ⁻¹ᵁ ProjSpace.chart k N i) := hW
  have loc : ∀ y : W, ∃ (V : T.Opens) (e : Fin 1 → Γ(L, V)), (y : S) ∈ g ⁻¹ᵁ V ∧ V ≤ φ ⁻¹ᵁ ProjSpace.chart k N i ∧
      IsFrame e := fun y => by
    obtain ⟨V, e, -, hy, hV, he⟩ := hL.exists_affine (x := g y) (V := φ ⁻¹ᵁ ProjSpace.chart k N i) (hW' y.2)
    exact ⟨V, e, hy, hV, he⟩
  choose V e hy hV he using loc
  refine sec_ext_of_cover (fun y => W ⊓ g ⁻¹ᵁ V y) (fun _ => inf_le_left)
    (fun y hyW => TopologicalSpace.Opens.mem_iSup.2 ⟨⟨y, hyW⟩, hyW, hy _⟩) fun y => ?_
  have hU : W ⊓ g ⁻¹ᵁ V y ≤ (g ≫ φ) ⁻¹ᵁ ProjSpace.chart k N i := inf_le_left.trans hW
  have hgV : g ⁻¹ᵁ V y ≤ (g ≫ φ) ⁻¹ᵁ ProjSpace.chart k N i := g.preimage_mono (hV y)

  have hpb : A.app (g ⁻¹ᵁ V y) (QCoh.pullbackSections g L (le_refl _) (e y 0)) =
      ProjSpace.pullRatio (g ≫ φ) (g ⁻¹ᵁ V y) i hgV j • B.app (g ⁻¹ᵁ V y) (QCoh.pullbackSections g L (le_refl _) (e y 0)) := by
    rw [QCoh.pullback_map_app_pullbackSections, QCoh.pullback_map_app_pullbackSections,
      hs i j (V y) (hV y) (e y 0), QCoh.pullbackSections_smul, ProjSpace.appLE_pullRatio]
  have hres : A.app (W ⊓ g ⁻¹ᵁ V y) (resM _ inf_le_right (QCoh.pullbackSections g L (le_refl _) (e y 0))) =
      ProjSpace.pullRatio (g ≫ φ) (W ⊓ g ⁻¹ᵁ V y) i hU j •
        B.app (W ⊓ g ⁻¹ᵁ V y) (resM _ inf_le_right (QCoh.pullbackSections g L (le_refl _) (e y 0))) := by
    rw [app_resM, app_resM, hpb, resM_smul, ProjSpace.resG_pullRatio]
  obtain ⟨a, ha⟩ := ((he y).pullback g (W ⊓ g ⁻¹ᵁ V y) inf_le_right).2 (resM _ inf_le_left t)
  rw [Fintype.linearCombination_apply, Fin.sum_univ_one] at ha
  rw [← app_resM, resM_smul, ← app_resM, ProjSpace.resG_pullRatio, ← ha]
  exact hsmul _ _ _ _ hres
end GlobalTheory.LineQuot
