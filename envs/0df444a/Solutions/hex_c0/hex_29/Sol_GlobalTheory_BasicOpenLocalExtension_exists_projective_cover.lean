-- Prove2me | solution 1 for GlobalTheory.BasicOpenLocalExtension.exists_projective_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:59:11.577165+00:00
-- url     : https://prove2.me/submissions/ad9d33b8-5561-4576-9452-5c41b0aa2433

import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_b0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemBasicOpenOfMemClosure
import Theorems.hex_a9.hex_18.Thm_GlobalTheory_BasicOpenLocalExtension_isIso_restrict
import Theorems.hex_78.hex_96.Thm_GlobalTheory_BasicOpenLocalExtension_exists_extension
import Theorems.hex_f8.hex_65.Thm_GlobalTheory_BasicOpenLocalExtension_dominant_toImage
import Theorems.hex_04.hex_63.Thm_GlobalTheory_BasicOpenLocalExtension_basicOpen_ratio_le
import Theorems.hex_09.hex_d3.Thm_GlobalTheory_BasicOpenLocalExtension_appLE_ratio_mul
import Theorems.hex_24.hex_b7.Thm_GlobalTheory_BasicOpenLocalExtension_iSup_basicOpen_X
import Theorems.hex_48.hex_26.Thm_GlobalTheory_BasicOpenLocalExtension_exists_generators
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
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
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.BasicOpenLocalExtension
theorem _root_.solution (R : Type) [CommRing R] (X : Scheme.{0}) [IsIntegral X]
    (f : X ⟶ Sp R) [IsProper f] :
    ∃ (X' : Scheme.{0}) (π : X' ⟶ X) (U : X.Opens),
      IsProjOver (π ≫ f) ∧ (U : Set X).Nonempty ∧ IsIso (π ∣_ U) := by
  classical
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : X.IsSeparated := ⟨by rw [← terminal.comp_from f]; infer_instance⟩
  have hx : ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U := fun x ↦ by
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨U, hU, hxU⟩
  choose U₀ hU₀ hxU₀ using hx
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ (U₀ x : Set X))
    (fun x ↦ (U₀ x).isOpen) fun x _ ↦ Set.mem_iUnion.2 ⟨x, hxU₀ x⟩
  let U : t → X.Opens := fun i ↦ U₀ i
  have hUa : ∀ i, IsAffineOpen (U i) := fun i ↦ hU₀ i
  have hU : IsOpenCover U := by
    refine IsOpenCover.mk (top_le_iff.1 fun x _ ↦ ?_)
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
    exact Opens.mem_iSup.2 ⟨⟨i, hi⟩, hxi⟩
  have hξ : genericPoint X ∈ ⋂ i, (U i : Set X) := Set.mem_iInter.2 fun i ↦
    ((genericPoint_spec X).mem_open_set_iff (U i).isOpen).2 ⟨i, trivial, hxU₀ i⟩
  obtain ⟨_, ⟨W, hW, rfl⟩, hξW, hWU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hξ
    (isOpen_iInter_of_finite fun i ↦ (U i).isOpen)
  change X.Opens at W
  have : IsAffine W.toScheme := hW
  have : Nonempty W := ⟨⟨_, hξW⟩⟩
  have hg : ∀ i (V : W.toScheme.Opens), V ≤ W.ι ⁻¹ᵁ U i := fun i V y _ ↦
    Set.mem_iInter.1 (hWU y.2) i
  choose s hs1 hs using fun i ↦ exists_generators f (U i) (hUa i)
  let o : ∀ i, s i := fun i ↦ ⟨1, hs1 i⟩
  obtain ⟨N, ⟨e⟩⟩ : ∃ N, Nonempty ((∀ i, s i) ≃ Fin (N + 1)) := by
    have : Nonempty (∀ i, s i) := ⟨o⟩
    refine ⟨Fintype.card (∀ i, s i) - 1, ⟨Fintype.equivFinOfCardEq ?_⟩⟩
    have := Fintype.card_pos (α := ∀ i, s i)
    omega
  let c : ∀ i, s i → Γ(W.toScheme, ⊤) := fun i x ↦ W.ι.appLE (U i) ⊤ (hg _ _) x.1
  let m : (∀ i, s i) → Γ(W.toScheme, ⊤) := fun J ↦ ∏ i, c i (J i)
  let ρ : CommRingCat.of R ⟶ Γ(W.toScheme, ⊤) := (Scheme.ΓSpecIso _).inv ≫ (W.ι ≫ f).appTop
  let F : MvPolynomial (Fin (N + 1)) R →+* Γ(W.toScheme, ⊤) :=
    MvPolynomial.eval₂Hom ρ.hom fun n ↦ m (e.symm n)
  have hFX : ∀ J, F (MvPolynomial.X (e J)) = m J := fun J ↦ by simp [F]
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R
  have hX : ∀ n, MvPolynomial.X n ∈ 𝒜 1 := fun n ↦ MvPolynomial.isHomogeneous_X R n
  have hF : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map F = ⊤ := by
    have h1 : F (MvPolynomial.X (e o)) = 1 := by
      rw [hFX]
      exact Finset.prod_eq_one fun i _ ↦ map_one _
    rw [Ideal.eq_top_iff_one, ← h1]
    refine Ideal.mem_map_of_mem _ ?_
    exact (HomogeneousIdeal.mem_irrelevant_iff _ _).2
      (DirectSum.decompose_of_mem_ne 𝒜 (hX _) one_ne_zero)
  let φ : W.toScheme ⟶ PSpace R N := Proj.fromOfGlobalSections 𝒜 F hF
  have hφ : φ ≫ PSpace.str R N = W.ι ≫ f := by
    rw [PSpace.str, Proj.fromOfGlobalSections_toSpecZero_assoc, spMap, ← Spec.map_comp]
    have : CommRingCat.ofHom (algebraMap R (𝒜 0)) ≫
        CommRingCat.ofHom (F.comp (algebraMap (𝒜 0) _)) = ρ := by
      ext r
      exact MvPolynomial.eval₂Hom_C _ _ r
    rw [this, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc]
    simp
  have : IsSeparated (PSpace.str R N) := by
    unfold PSpace.str
    infer_instance
  have : QuasiCompact (φ ≫ PSpace.str R N) := inferInstance
  have : QuasiCompact φ := QuasiCompact.of_comp φ (PSpace.str R N)
  have := dominant_toImage φ
  have hq : W.ι ≫ f = φ.toImage ≫ φ.imageι ≫ PSpace.str R N := by
    rw [Scheme.Hom.toImage_imageι_assoc, hφ]
  have : IsReduced φ.image := IsSchemeTheoreticallyDominant.isReduced φ.toImage
  obtain ⟨π, hπ⟩ := exists_extension f (φ.imageι ≫ PSpace.str R N) φ.toImage W.ι hq U hU hUa hg
    (κ := fun i ↦ s i) (fun i x ↦ x.1) o (fun _ ↦ rfl) hs
    (fun J ↦ φ.imageι ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X (e J)))
    (by
      refine IsOpenCover.mk ?_
      rw [← Scheme.Hom.preimage_iSup,
        e.iSup_comp (g := fun n ↦ Proj.basicOpen 𝒜 (MvPolynomial.X n)), iSup_basicOpen_X,
        Scheme.Hom.preimage_top])
    (fun J' J ↦ φ.imageι.app _ (ratio 𝒜 (hX (e J)) (hX (e J'))))
    (fun J' J ↦ by
      rw [← Scheme.preimage_basicOpen]
      exact fun y hy ↦ basicOpen_ratio_le 𝒜 _ _ hy)
    (fun J i x ↦ by
      have h1 : F (MvPolynomial.X (e (Function.update J i x))) * c i (J i) =
          F (MvPolynomial.X (e J)) * c i x := by
        rw [hFX, hFX]
        simp only [m]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ (fun k ↦ c k (J k)) (Finset.mem_univ i), Function.update_self,
          Finset.prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]]
        ring
      have h2 := appLE_ratio_mul 𝒜 F hF (hX (e J)) (hX (e (Function.update J i x)))
        (φ.toImage ⁻¹ᵁ φ.imageι ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X (e J)))
        (by rw [← Scheme.Hom.comp_preimage, Scheme.Hom.toImage_imageι]) h1
      have h3 : ∀ (V : W.toScheme.Opens) (y : s i),
          W.toScheme.presheaf.map (homOfLE le_top : V ⟶ ⊤).op (c i y) =
            W.ι.appLE (U i) V (hg _ _) y.1 := fun V y ↦ by
        simp only [c]
        rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
      rw [h3, h3] at h2
      rw [← h2, ← CommRingCat.comp_apply, Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE,
        Scheme.Hom.appLE_comp_appLE]
      simp only [Scheme.Hom.toImage_imageι]
      rfl)
  have hπf : φ.imageι ≫ PSpace.str R N = π ≫ f :=
    ext_of_isDominant φ.toImage (by rw [← hq, reassoc_of% hπ])
  have : IsSeparated (π ≫ f) := hπf ▸ inferInstance
  have : IsSeparated π := IsSeparated.of_comp π f
  exact ⟨φ.image, π, W, ⟨N, φ.imageι, inferInstance, hπf⟩, ⟨_, hξW⟩,
    isIso_restrict π W φ.toImage hπ⟩
end GlobalTheory.BasicOpenLocalExtension
