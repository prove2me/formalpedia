-- Prove2me | solution 1 for GlobalTheory.PicZeroVan.cechLB_acyclic_of_additive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:58:07.377377+00:00
-- url     : https://prove2.me/submissions/ccac5394-01d8-4cfe-82c6-ebf0de7104e7

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_22.hex_da.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianProjectiveBaseChange
import Definitions.hex_42.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechLBHomologyZeroEquivSections
import Definitions.hex_0a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechLBHomologyFiniteOfAffineCover
import Definitions.hex_68.hex_52.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FinrankCechLBHomologyExtProdStatement
import Definitions.hex_fb.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechComplexAcyclicAdditiveLineBundleNoSections
import Theorems.hex_6c.hex_09.Thm_GlobalTheory_PicZeroVan_isPullback_mul_snd
import Theorems.hex_70.hex_25.Thm_GlobalTheory_PicZeroVan_exists_fin_affine_cover
import Theorems.hex_38.hex_1d.Thm_GlobalTheory_PicZeroVan_tw_pull_triv
import Theorems.hex_a1.hex_f9.Thm_GlobalTheory_PicZeroVan_nontrivial_secOnR_triv
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_16.hex_13.Thm_GlobalTheory_AbLaw_cechLB_homology_finite_of_affine_cover
import Theorems.hex_4a.hex_6b.Thm_GlobalTheory_AbLaw_cechLB_homology_zero_equiv_sections
import Theorems.hex_39.hex_96.Thm_GlobalTheory_AbLaw_isLB_tw
import Theorems.hex_86.hex_b0.Thm_GlobalTheory_AbProj_abelian_projective_baseChange
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_71.hex_93.Thm_GlobalTheory_T_finrank_cechLB_homology_extProd_alt
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.PicZeroVan
namespace GlobalTheory.PicZeroVan
theorem _root_.solution : ∀ (K : Type) [Field K] [IsAlgClosed K] (P : PolAV (Spec (CommRingCat.of K))) (M : LB P.A.left), M.IsLB → (∃ w : LB.Iso (M.pull μ[P.A].left) (tw (M.pull (fst P.A P.A).left) (M.pull (snd P.A P.A).left) 1), w.IsGen) → (∀ (σ : LB.Sec M) i, σ.f i = 0) → ∀ (κ : Type) [LinearOrder κ] [Fintype κ] (D : κ → P.A.left.Opens), (∀ i, IsAffineOpen (D i)) → ⨆ i, D i = ⊤ → (cechLB P.A.hom M D).Acyclic := by
  intro K _ _ P M hM ⟨w, hw⟩ hσ κ _ _ D hD hD'
  obtain ⟨⟨hproj, hsep⟩, -⟩ := AbProj.abelian_projective_baseChange K P
  have := P.isAb.proper
  have hO := Inh.trivLB_isLB P.A.left
  have h₀ : IsPullback (fst P.A P.A).left (snd P.A P.A).left P.A.hom P.A.hom :=
    IsPullback.of_hasPullback P.A.hom P.A.hom
  have h₁ := isPullback_mul_snd P.A
  have : CompactSpace P.A.left := QuasiCompact.compactSpace_of_compactSpace P.A.hom
  have : QuasiCompact (fst P.A P.A).left :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) h₀.flip inferInstance
  have : CompactSpace (P.A ⊗ P.A).left :=
    QuasiCompact.compactSpace_of_compactSpace (fst P.A P.A).left
  have : Nonempty P.A.left := ⟨η[P.A].left (Classical.arbitrary (Spec (CommRingCat.of K)))⟩
  obtain ⟨k, E, hE, hE'⟩ := exists_fin_affine_cover (P.A ⊗ P.A).left
  have finM := cechLB_homology_finite_of_affine_cover K _ P.A.hom M κ D hM hsep hproj hD hD'
  have finO := cechLB_homology_finite_of_affine_cover K _ P.A.hom _ κ D hO hsep hproj hD hD'
  have k₀ := GlobalTheory.T.finrank_cechLB_homology_extProd_alt K _ _ _ _ _ _ _ M M h₀ hM hM hsep hsep κ D κ D _ E hD hD' hD hD' hE hE'
    finM finM
  have k₁ := GlobalTheory.T.finrank_cechLB_homology_extProd_alt K _ _ _ _ _ _ _ M _ h₁ hM hO hsep hsep κ D κ D _ E hD hD' hD hD' hE hE'
    finM finO
  have hf : μ[P.A].left ≫ P.A.hom = (fst P.A P.A).left ≫ P.A.hom :=
    (Over.w μ[P.A]).trans (Over.w (fst P.A P.A)).symm
  rw [hf, ← tw_pull_triv] at k₁
  have iso : cechLB ((fst P.A P.A).left ≫ P.A.hom)
      (tw (M.pull μ[P.A].left) ((Inh.trivLB P.A.left).pull (snd P.A P.A).left) 0) E ≅
      cechLB ((fst P.A P.A).left ≫ P.A.hom)
        (tw (M.pull (fst P.A P.A).left) (M.pull (snd P.A P.A).left) 1) E :=
    (cechLBTwZero _ E (LB.isLB_pull hM _) (LB.isLB_pull hO _)).symm ≪≫
      cechLBCongr _ E (LB.isLB_pull hM _) (isLB_tw (LB.isLB_pull hM _) (LB.isLB_pull hM _) 1) w hw
  have hO₀ : 0 < Module.finrank K ((cechLB P.A.hom (Inh.trivLB P.A.left) D).homology 0) := by
    obtain ⟨e⟩ := cechLB_homology_zero_equiv_sections K _ P.A.hom (Inh.trivLB P.A.left) κ D hD'
    have := nontrivial_secOnR_triv P.A.hom
    have := e.toEquiv.nontrivial
    have := finO 0
    exact Module.finrank_pos
  have hM₀ : Module.finrank K ((cechLB P.A.hom M D).homology 0) = 0 := by
    obtain ⟨e⟩ := cechLB_homology_zero_equiv_sections K _ P.A.hom M κ D hD'
    have : Subsingleton (LB.Sec M) := ⟨fun a b => by
      obtain ⟨a, ha⟩ := a
      obtain ⟨b, hb⟩ := b
      congr 1
      funext i
      exact (hσ ⟨a, ha⟩ i).trans (hσ ⟨b, hb⟩ i).symm⟩
    have := (SecOnR.topEquiv P.A.hom M).toEquiv.subsingleton
    have := e.toEquiv.subsingleton
    exact Module.finrank_zero_of_subsingleton
  have key : ∀ n, Module.finrank K ((cechLB P.A.hom M D).homology n) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have hz := k₀ n
      rw [Finset.sum_eq_zero fun x hx => ?_,
        ← (HomologicalComplex.homologyMapIso iso n).toLinearEquiv.finrank_eq, k₁ n,
        Finset.sum_eq_zero_iff] at hz
      · exact (mul_eq_zero.1 (hz (n, 0) (by simp))).resolve_right hO₀.ne'
      · have hx' : x.1 + x.2 = n := by simpa using hx
        rcases Nat.eq_zero_or_pos x.2 with h | h
        · rw [h, hM₀, mul_zero]
        · rw [ih x.1 (by omega), zero_mul]
  intro n
  have := finM n
  have : Subsingleton ((cechLB P.A.hom M D).homology n) := Module.finrank_zero_iff.1 (key n)
  exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
    (ModuleCat.isZero_of_subsingleton _)
end GlobalTheory.PicZeroVan
