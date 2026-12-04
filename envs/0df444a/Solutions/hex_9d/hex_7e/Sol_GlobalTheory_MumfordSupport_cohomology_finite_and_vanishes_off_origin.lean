-- Prove2me | solution 1 for GlobalTheory.MumfordSupport.cohomology_finite_and_vanishes_off_origin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:03:25.004945+00:00
-- url     : https://prove2.me/submissions/32c87fe8-1023-42a6-9f7f-6f4c5ab54431

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_22.hex_da.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianProjectiveBaseChange
import Definitions.hex_88.hex_79.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSmulHomologyEqZeroOfAcyclicFibre
import Definitions.hex_43.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechLBHomologyFiniteOfAffineCoverStatement
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MumfordBundleFibreCechAcyclicOffOriginStatement
import Definitions.hex_7d.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MumfordBundleCechFiniteVanishesOffOrigin
import Theorems.hex_8b.hex_46.Thm_GlobalTheory_MumfordSupport_exists_iso_pull_pull
import Theorems.hex_4b.hex_18.Thm_GlobalTheory_MumfordSupport_isAffineOpen_biInf_of_isSeparated
import Theorems.hex_84.hex_f1.Thm_GlobalTheory_AbLaw_flat_cechLB_X
import Theorems.hex_86.hex_b0.Thm_GlobalTheory_AbProj_abelian_projective_baseChange
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_9d.hex_76.Thm_GlobalTheory_T_finite_cechLB_homology_of_affine_cover
import Theorems.hex_f8.hex_9e.Thm_GlobalTheory_T_mumfordBundle_fibre_cech_acyclic_off_origin
import Theorems.hex_f0.hex_80.Thm_GlobalTheory_exists_smul_homology_eq_zero_of_acyclic_fibre
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.MumfordSupport
namespace GlobalTheory.MumfordSupport
theorem _root_.solution : ∀ (K : Type) [Field K] [IsAlgClosed K] (P : PolAV (Spec (CommRingCat.of K))) (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ P.A.left) (Y : Scheme.{0}) (π : Y ⟶ (P.A ⊗ P.A).left) (f : Y ⟶ Spec (CommRingCat.of R)), IsPullback π f (fst P.A P.A).left t → IsOpenImmersion t → ∀ (κ : Type) [LinearOrder κ] [Fintype κ] (D : κ → Y.Opens), (∀ i, IsAffineOpen (D i)) → ⨆ i, D i = ⊤ → IsNoetherianRing R ∧ (∀ p, Module.Flat R ((cechLB f ((translDiff P.A P.L (𝟙 P.A)).pull π) D).X p)) ∧ (∀ p, Module.Finite R ((cechLB f ((translDiff P.A P.L (𝟙 P.A)).pull π) D).homology p)) ∧ ∀ χ : R →+* K, (Spec.map (CommRingCat.ofHom χ) ≫ t) ≫ P.A.hom = 𝟙 _ → Spec.map (CommRingCat.ofHom χ) ≫ t ≠ η[P.A].left → ∀ p, ∃ r : R, χ r ≠ 0 ∧ ∀ z : (cechLB f ((translDiff P.A P.L (𝟙 P.A)).pull π) D).homology p, r • z = 0 := by
  intro K _ _ P R _ t Y π f h ht κ _ _ D hD hc
  obtain ⟨-, H⟩ := AbProj.abelian_projective_baseChange K P
  obtain ⟨hproj, hsep, hsm, -, -, -⟩ := H R t Y π f h
  have := P.isAb.smooth
  have hN : IsNoetherianRing R := by
    haveI : IsLocallyNoetherian (Spec (CommRingCat.of R)) :=
      LocallyOfFiniteType.isLocallyNoetherian (t ≫ P.A.hom)
    exact (isLocallyNoetherian_Spec (R := CommRingCat.of R)).1 inferInstance
  have hF : (translDiff P.A P.L (𝟙 P.A)).IsLB := LB.isLB_linComb P.isLB _ _
  have hM := LB.isLB_pull hF π
  have hI := isAffineOpen_biInf_of_isSeparated f hD
  have hflat : ∀ p, Module.Flat R ((cechLB f ((translDiff P.A P.L (𝟙 P.A)).pull π) D).X p) :=
    flat_cechLB_X f hM hI
  have hfin := GlobalTheory.T.finite_cechLB_homology_of_affine_cover R Y f _ κ D hM hsep hproj hD hc
  refine ⟨hN, hflat, hfin, fun χ h₁ h₂ => ?_⟩
  refine exists_smul_homology_eq_zero_of_acyclic_fibre R K χ _ (Fintype.card κ)
    (fun p hp => isZero_cechLB_X _ _ _ hp.le) hflat hfin ?_
  have h' := IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom χ))
  obtain ⟨w, hw⟩ := exists_iso_pull_pull hF π (pullback.fst f (Spec.map (CommRingCat.ofHom χ)))
  have hac := GlobalTheory.T.mumfordBundle_fibre_cech_acyclic_off_origin K P _ _ _ _ (h'.paste_horiz h) h₁ h₂ κ
    (fun i => pullback.fst f (Spec.map (CommRingCat.ofHom χ)) ⁻¹ᵁ D i)
    (fun i => isAffineOpen_preimage_of_isPullback h' (hD i))
    (by rw [← Scheme.Hom.preimage_iSup, hc]; rfl)
  have e := cechLBBaseChangeIso hM h' hI ≪≫
    cechLBCongr _ _ (LB.isLB_pull hM _) (LB.isLB_pull hF _) w hw
  exact fun p => (hac p).of_iso e.symm
end GlobalTheory.MumfordSupport
