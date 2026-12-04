-- Prove2me | solution 1 for P2M_GlobalTheory_HodgeCoh_hodgePull_hodgeTrace___ed5be90e534f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:07:47.127147+00:00
-- url     : https://prove2.me/submissions/7cf3216a-58f2-4cf3-aa27-b770b7d7f048

import Mathlib
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgePull
import Definitions.hex_41.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormResFormPullFormPull
import Theorems.hex_0b.hex_a6.Thm_GlobalTheory_HodgeCoh_cohOn_pull_pull
import Theorems.hex_96.hex_66.Thm_GlobalTheory_HodgeCoh_cohOn_pull_congr
import Theorems.hex_46.hex_a5.Thm_P2M_GlobalTheory_HodgeCoh_omegaTrace_comp_omegaPull___4f0f80c80e67
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_ff.hex_c5.Thm_GlobalTheory_cohOn_map_pull
import Theorems.hex_94.hex_57.Thm_GlobalTheory_cohOn_pull_map
import Theorems.hex_ab.hex_52.Thm_GlobalTheory_cohOn_pushforwardEquiv_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15



set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HodgeCoh GlobalTheory.CechDR
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HodgeCoh
namespace GlobalTheory.HodgeCoh
theorem _root_.solution : ∀ {k : Type} [CommRing k] {X X' : Scheme.{0}} {s : X ⟶ Sp k} {s' : X' ⟶ Sp k} {f : X' ⟶ X} [IsFinite f] [Etale f] (hf : f ≫ s = s') (V : X.Opens) (j q : ℕ) (x : hodgeH s' j q), hodgePull (f := V.ι) (s' := V.ι ≫ s) rfl j q (hodgeTrace hf j q x) = hodgeTrace (f := f ∣_ V) (s := V.ι ≫ s) (s' := (f ⁻¹ᵁ V).ι ≫ s') (by rw [← hf, ← Category.assoc, morphismRestrict_ι, Category.assoc]) j q (hodgePull (f := (f ⁻¹ᵁ V).ι) rfl j q x) := by
  intro k _ X X' s s' f _ _ hf V j q x
  letI := algΓ s; letI := algΓ s'; letI := algΓ (V.ι ≫ s); letI := algΓ ((f ⁻¹ᵁ V).ι ≫ s')
  have hg : f ∣_ V ≫ V.ι ≫ s = (f ⁻¹ᵁ V).ι ≫ s' := by
    rw [← hf, ← Category.assoc, morphismRestrict_ι, Category.assoc]
  obtain ⟨y, rfl⟩ := (coh.pushforwardEquiv k (appTop_algebraMap hf) (Omega s' j) q).surjective x
  have e1 : hodgeTrace hf j q (coh.pushforwardEquiv k (appTop_algebraMap hf) (Omega s' j) q y) =
      cohOn.map k (omegaTrace hf j) ⊤ q y :=
    congrArg (cohOn.map k (omegaTrace hf j) ⊤ q)
      ((coh.pushforwardEquiv k (appTop_algebraMap hf) (Omega s' j) q).symm_apply_apply y)
  have e4 := cohOn.pull_map (σ := RingHom.id k) (appTop_algebraMap (f := V.ι) (s := s) rfl)
    (omegaPull rfl j) (omegaTrace hf j) (le_refl (V.ι ⁻¹ᵁ ⊤)) (n := q) y
  rw [omegaTrace_comp_omegaPull_ι hf V hg j] at e4
  have e5 := cohOn.map_pull (σ := RingHom.id k) (appTop_algebraMap (f := V.ι) (s := s) rfl)
    (pushRestrict s' f V j) (omegaTrace hg j) (le_refl (V.ι ⁻¹ᵁ ⊤)) (n := q) y
  rw [e1]
  refine e4.trans (e5.symm.trans ?_)
  change _ = cohOn.map k (omegaTrace hg j) ⊤ q
      ((coh.pushforwardEquiv k (appTop_algebraMap hg) (Omega ((f ⁻¹ᵁ V).ι ≫ s') j) q).symm _)
  congr 1
  refine ((coh.pushforwardEquiv k (appTop_algebraMap hg) (Omega ((f ⁻¹ᵁ V).ι ≫ s') j) q).eq_symm_apply).2 ?_
  have hw : (f ⁻¹ᵁ V).ι ≫ f = f ∣_ V ≫ V.ι := (morphismRestrict_ι f V).symm
  have s1 := cohOn_pull_pull (appTop_algebraMap (f := V.ι) (s := s) rfl) (appTop_algebraMap hg)
    (appTop_algebraMap (f := f ∣_ V ≫ V.ι) (s := s) (s' := (f ⁻¹ᵁ V).ι ≫ s')
      (by rw [Category.assoc, hg]))
    (pushRestrict s' f V j) (𝟙 _) (le_refl (V.ι ⁻¹ᵁ ⊤)) (le_refl _) (le_refl _) q y
  have s2 := cohOn_pull_pull (appTop_algebraMap hf)
    (appTop_algebraMap (f := (f ⁻¹ᵁ V).ι) (s := s') rfl)
    (appTop_algebraMap (f := (f ⁻¹ᵁ V).ι ≫ f) (s := s) (s' := (f ⁻¹ᵁ V).ι ≫ s')
      (by rw [Category.assoc, hf]))
    (𝟙 _) (omegaPull rfl j) (le_refl (f ⁻¹ᵁ ⊤)) (le_refl _) (le_refl _) q y
  have s3 := cohOn_pull_congr hw
    (appTop_algebraMap (f := (f ⁻¹ᵁ V).ι ≫ f) (s := s) (s' := (f ⁻¹ᵁ V).ι ≫ s')
      (by rw [Category.assoc, hf]))
    (appTop_algebraMap (f := f ∣_ V ≫ V.ι) (s := s) (s' := (f ⁻¹ᵁ V).ι ≫ s')
      (by rw [Category.assoc, hg]))
    (G := Omega ((f ⁻¹ᵁ V).ι ≫ s') j)
    (𝟙 ((Scheme.Modules.pushforward f).obj (Omega s' j)) ≫
      (Scheme.Modules.pushforward f).map (omegaPull (f := (f ⁻¹ᵁ V).ι) rfl j) ≫
        (Scheme.Modules.pushforwardComp (f ⁻¹ᵁ V).ι f).hom.app _)
    (V := ⊤) (W := (f ⁻¹ᵁ V).ι ⁻¹ᵁ (f ⁻¹ᵁ ⊤)) (le_refl _) (fun _ _ ↦ trivial) q y
  have hm : pushRestrict s' f V j ≫ (Scheme.Modules.pushforward V.ι).map (𝟙 _) ≫
        (Scheme.Modules.pushforwardComp (f ∣_ V) V.ι).hom.app _ =
      (𝟙 ((Scheme.Modules.pushforward f).obj (Omega s' j)) ≫
        (Scheme.Modules.pushforward f).map (omegaPull (f := (f ⁻¹ᵁ V).ι) rfl j) ≫
          (Scheme.Modules.pushforwardComp (f ⁻¹ᵁ V).ι f).hom.app _) ≫
        (Scheme.Modules.pushforwardCongr hw).hom.app _ := by
    simp [pushRestrict]
  refine Eq.trans (cohOn.pushforwardEquiv_apply k (appTop_algebraMap hg) _ ⊤ q _) (s1.trans ?_)
  rw [hm]
  refine s3.symm.trans ?_
  exact s2.symm
end GlobalTheory.HodgeCoh
