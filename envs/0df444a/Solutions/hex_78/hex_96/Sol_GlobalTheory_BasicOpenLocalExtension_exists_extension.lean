-- Prove2me | solution 1 for GlobalTheory.BasicOpenLocalExtension.exists_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:47:17.749705+00:00
-- url     : https://prove2.me/submissions/f376c2f9-ed95-4594-8bff-eb3a1a588673

import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_b0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemBasicOpenOfMemClosure
import Theorems.hex_1d.hex_38.Thm_GlobalTheory_BasicOpenLocalExtension_exists_glue
import Theorems.hex_fa.hex_35.Thm_GlobalTheory_BasicOpenLocalExtension_exists_local_ext
import Theorems.hex_d0.hex_04.Thm_GlobalTheory_BasicOpenLocalExtension_exists_index
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.pointOfPrime_primeIdealOf
attribute [local simp] GlobalTheory.QCoh.primeIdealOf_pointOfPrime
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.QCoh.sectionsBaseLinear_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinearEquiv_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinear_add
attribute [local simp] GlobalTheory.QCoh.stalkLinear_zero
attribute [local simp] GlobalTheory.QCoh.structureRingHom_id
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open GlobalTheory GlobalTheory.BasicOpenLocalExtension
namespace GlobalTheory.BasicOpenLocalExtension
theorem _root_.solution {S T X Y : Scheme.{0}} [IsReduced T] [X.IsSeparated] (f : X ⟶ S)
    [UniversallyClosed f] (q : Y ⟶ S) (j : T ⟶ Y) [IsSchemeTheoreticallyDominant j] [QuasiCompact j]
    (g : T ⟶ X) (hq : g ≫ f = j ≫ q) {ι : Type} [DecidableEq ι] (U : ι → X.Opens)
    (hU : IsOpenCover U) (hUa : ∀ i, IsAffineOpen (U i)) (hg : ∀ i (W : T.Opens), W ≤ g ⁻¹ᵁ U i)
    {κ : ι → Type} (a : ∀ i, κ i → Γ(X, U i)) (o : ∀ i, κ i) (ho : ∀ i, a i (o i) = 1)
    (hgen : ∀ i, Subring.closure
      (Set.range (f.appLE ⊤ (U i) (le_preimage_top f _)) ∪ Set.range (a i)) = ⊤)
    (D : (∀ i, κ i) → Y.Opens) (hD : IsOpenCover D) (s : ∀ J' J, Γ(Y, D J))
    (hs : ∀ J' J, Y.basicOpen (s J' J) ≤ D J')
    (hrel : ∀ J i x, j.app (D J) (s (Function.update J i x) J) *
      g.appLE (U i) (j ⁻¹ᵁ D J) (hg _ _) (a i (J i)) = g.appLE (U i) (j ⁻¹ᵁ D J) (hg _ _) (a i x)) :
    ∃ π : Y ⟶ X, j ≫ π = g := by
  have : IsReduced Y := IsSchemeTheoreticallyDominant.isReduced j
  let V : {p : ι × (∀ i, κ i) // p.2 p.1 = o p.1} → Y.Opens := fun p ↦ D p.1.2
  have hV : IsOpenCover V := by
    refine IsOpenCover.mk (top_le_iff.1 fun y _ ↦ ?_)
    obtain ⟨i, hi⟩ := exists_index f q j g hq U hU hg y
    obtain ⟨J, hJ⟩ := hD.exists_mem y
    have h := hi (D J) (s (Function.update J i (o i)) J) (a i (J i)) hJ
      (by rw [hrel, ho, map_one])
    exact Opens.mem_iSup.2 ⟨⟨(i, Function.update J i (o i)), by simp⟩, hs _ _ h⟩
  have H : ∀ p, ∃ h : (V p).toScheme ⟶ X, j ∣_ V p ≫ h = (j ⁻¹ᵁ V p).ι ≫ g := by
    rintro ⟨⟨i, J⟩, hJ⟩
    refine exists_local_ext j g (D J) (U i) (hUa i) (hg _ _) (j.app_injective _) fun b ↦ ?_
    have hb : b ∈ ((j.app (D J)).hom.range).comap (g.appLE (U i) (j ⁻¹ᵁ D J) (hg _ _)).hom := by
      refine (Subring.closure_le.2 ?_ : Subring.closure _ ≤ _) ((hgen i).ge trivial)
      rintro _ (⟨r, rfl⟩ | ⟨x, rfl⟩)
      · refine ⟨q.appLE ⊤ (D J) (le_preimage_top q _) r, ?_⟩
        rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.app_eq_appLE,
          Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
        simp only [hq]
      · refine ⟨s (Function.update J i x) J, ?_⟩
        have := hrel J i x
        rwa [show J i = o i from hJ, ho, map_one, mul_one] at this
    exact hb
  choose h hh using H
  exact exists_glue j g V hV h hh
end GlobalTheory.BasicOpenLocalExtension
