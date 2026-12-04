-- Prove2me | solution 1 for GlobalTheory.GalTrace.appSec_secTrace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:06:47.215514+00:00
-- url     : https://prove2.me/submissions/723e91bd-122d-441d-9ae5-25aea3c8efbe

import Mathlib
import Definitions.hex_c1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGaloisCover
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_41.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormResFormPullFormPull
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_98.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgeTraceHodgePull
import Theorems.hex_22.hex_fd.Thm_GlobalTheory_GalTrace_eq_zero_of_valR
import Theorems.hex_8a.hex_dd.Thm_GlobalTheory_GalTrace_exists_lift
import Theorems.hex_16.hex_dd.Thm_GlobalTheory_GalTrace_valR_secTrace
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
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
import Theorems.hex_b8.hex_77.Thm_GlobalTheory_W1_IsGal_act_mul
import Theorems.hex_3c.hex_37.Thm_GlobalTheory_W1_IsGal_etale
import Theorems.hex_d9.hex_60.Thm_GlobalTheory_W1_IsGal_fibre_cx
import Theorems.hex_78.hex_7e.Thm_GlobalTheory_W1_IsGal_isFinite
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_ba.hex_02.Thm_GlobalTheory_isReduced_of_smooth_of_isReduced
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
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
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15



set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HodgeCoh GlobalTheory.CechDR KaehlerDifferential GlobalTheory.W1
set_option autoImplicit false
open Opposite TensorProduct Limits GlobalTheory.Points
noncomputable section
open GlobalTheory GlobalTheory.GalTrace
namespace GlobalTheory.GalTrace
theorem _root_.solution {Z Y W : Scheme.{0}} {s : Z ⟶ Sp ℂ} [Smooth s] {s' : Y ⟶ Sp ℂ}
    {c : Y ⟶ Z} (hc : c ≫ s = s') [IsFinite c] [Etale c] {sW : W ⟶ Sp ℂ} {π : W ⟶ Z}
    (hπ : π ≫ s = sW) {w : W ⟶ Y} (hw : w ≫ c = π) [Surjective w] {G : Type} [Group G]
    {act : G → (W ⟶ W)} (hG : IsGal π hπ G act)
    (hst : ∀ a b : CxPts sW (RingHom.id ℂ),
      a.1 ≫ w = b.1 ≫ w ↔ ∃ g : G, act g ≫ w = w ∧ b.1 = a.1 ≫ act g)
    {R : Finset G} (hR : ∀ g : G, ∃! r, r ∈ R ∧ act g ≫ w = act r ≫ w)
    (hσ : ∀ r, (act r ≫ w) ≫ c = π) (U : Z.Opens) (hU : IsAffineOpen U) (b : Sec s' (c ⁻¹ᵁ U)) :
    appSec s sW π U (secTrace s s' hU b) =
      ∑ r ∈ R, Sec.res sW (preimage_le (hσ r) U) (appSec s' sW (act r ≫ w) (c ⁻¹ᵁ U) b) := by
  have hπf := hG.isFinite
  have hπe := hG.etale
  have hinv := hG.act_comp
  have hmul := hG.act_mul
  have hgal := hG.fibre_cx
  haveI : IsFinite w := by
    have : IsFinite (w ≫ c) := hw ▸ hπf
    exact IsFinite.of_comp w c
  haveI : Smooth sW := by rw [← hπ]; infer_instance
  haveI : IsReduced W := GlobalTheory.isReduced_of_smooth_of_isReduced sW
  rw [← sub_eq_zero]
  refine eq_zero_of_valR sW (V := π ⁻¹ᵁ U) _ fun x hx hxU ↦ ?_
  have hx' : ∀ t : Sp ℂ ⟶ W, t ≫ π = x ≫ π → t ≫ sW = spMap (RingHom.id ℂ) := fun t ht ↦ by
    rw [← hπ, ← Category.assoc, ht, Category.assoc, hπ, hx]
    exact (Spec.map_id _).symm
  have ha : ∀ g, (x ≫ act g) ≫ π = x ≫ π := fun g ↦ by rw [Category.assoc, hinv]
  have key := valR_secTrace s s' c hU (x ≫ π) hxU R (fun r ↦ x ≫ act r ≫ w)
    (fun r ↦ by rw [Category.assoc, hσ]) (fun r hr r' hr' e ↦ ?_) (fun t ht ↦ ?_) b
  · let v : Sec sW (π ⁻¹ᵁ U) →+* ℂ := (valMap x (π ⁻¹ᵁ U) hxU).hom
    have hv : ∀ f : Sec sW (π ⁻¹ᵁ U), valR x (π ⁻¹ᵁ U) f = v f := valR_eq x _ hxU
    rw [hv, map_sub, map_sum, sub_eq_zero, ← hv]
    refine ((valR_comp x π U _).symm.trans key).trans (Finset.sum_congr rfl fun r _ ↦ ?_)
    rw [← hv]
    exact (valR_comp x (act r ≫ w) (c ⁻¹ᵁ U) b).trans
      (valR_res x (preimage_le (hσ r) U) hxU _).symm
  · obtain ⟨g, hg, e'⟩ := (hst ⟨x ≫ act r, hx' _ (ha r)⟩ ⟨x ≫ act r', hx' _ (ha r')⟩).1
      (by simpa only [Category.assoc] using e)
    have e2 : r' = g * r :=
      ((hgal ⟨x, hx' x rfl⟩ ⟨x ≫ act r', hx' _ (ha r')⟩).1 (ha r').symm).unique rfl
        (e'.trans (by rw [hmul, Category.assoc]))
    exact (hR r').unique ⟨hr, by rw [e2, hmul, Category.assoc, hg]⟩ ⟨hr', rfl⟩
  · obtain ⟨x', hx''⟩ := exists_lift w t
    have e1 : x' ≫ π = x ≫ π := by rw [← ht, ← hx'', Category.assoc, hw]
    obtain ⟨g, hg⟩ := ((hgal ⟨x, hx' x rfl⟩ ⟨x', hx' x' e1⟩).1 e1.symm).exists
    obtain ⟨r, hr, e⟩ := (hR g).exists
    refine ⟨r, hr, ?_⟩
    change x' = x ≫ act g at hg
    rw [← e, ← hx'', hg, Category.assoc]
end GlobalTheory.GalTrace
