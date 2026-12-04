-- Prove2me | solution 1 for GlobalTheory.AmpleNear.exists_affine_loci_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:13:00.005004+00:00
-- url     : https://prove2.me/submissions/d900569b-f56a-4c4f-b747-20be92932ea9

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_9a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FirstCohomologyVanishesOfIsoOfIsGen
import Definitions.hex_6c.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SerreVanishingH1Twist
import Definitions.hex_de.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSectionLiftFibreNoFirstCohomologyStatement
import Definitions.hex_a2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SectionPull
import Definitions.hex_15.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProperOfIsProjBy
import Definitions.hex_29.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsHomogeneousXPowMulAddXPowMul
import Definitions.hex_99.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfVeryAmpleBy
import Definitions.hex_1f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_VeryAmpleByPw
import Definitions.hex_32.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_VeryAmpleByPwOfAffineLoci
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleIffVeryAmpleBy
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_db.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RelAmpleNearFibreFlatProjective
import Theorems.hex_0b.hex_e8.Thm_GlobalTheory_AmpleNear_exists_nhds_quasiFinite
import Theorems.hex_6d.hex_21.Thm_GlobalTheory_AmpleNear_exists_isAffineHom
import Theorems.hex_99.hex_d4.Thm_GlobalTheory_AmpleNear_exists_hom_preimage_eq
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_da.hex_41.Thm_GlobalTheory_Cartier_nonzeroLocus_secPull
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_1c.hex_a8.Thm_GlobalTheory_nonzeroLocus_secPull
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw TopologicalSpace
open GlobalTheory GlobalTheory.AmpleNear
variable {Y Y₀ : Scheme.{0}} {R K : Type} [CommRing R] [Field K]
namespace GlobalTheory.AmpleNear
theorem _root_.solution (f : Y ⟶ Spec (CommRingCat.of R)) [IsProper f] (H : LB Y)
    (hH : H.IsLB) {n : ℕ} (s : Fin (n + 1) → LB.Sec H) (g : R →+* K) (π : Y₀ ⟶ Y)
    (f₀ : Y₀ ⟶ Spec (CommRingCat.of K)) (h : IsPullback π f₀ f (Spec.map (CommRingCat.ofHom g)))
    (hs : ⨆ i, π ⁻¹ᵁ nonzeroLocus (s i) = ⊤) (hs' : ∀ i, IsAffineOpen (π ⁻¹ᵁ nonzeroLocus (s i))) :
    ∃ r : R, g r ≠ 0 ∧ ∀ (Y' : Scheme.{0}) (π' : Y' ⟶ Y) f', IsPullback π' f' f
      (Scheme.Opens.ι (X := Spec (CommRingCat.of R)) (PrimeSpectrum.basicOpen r)) →
      ⨆ i, π' ⁻¹ᵁ nonzeroLocus (s i) = ⊤ ∧ ∀ i, IsAffineOpen (π' ⁻¹ᵁ nonzeroLocus (s i)) := by
  let W : Y.Opens := ⨆ i, nonzeroLocus (s i)
  obtain ⟨P, q, φ, D, hq, hφ, hD, hD', hφD⟩ := exists_hom_preimage_eq (W.ι ≫ f) (H.pull W.ι)
    (LB.isLB_pull hH _) (fun i => secPull (s i) W.ι) (by
      simp only [nonzeroLocus_secPull]
      rw [← Scheme.Hom.preimage_iSup]
      exact W.ι_preimage_self)
  simp only [nonzeroLocus_secPull] at hφD
  have key : ∀ {Z : Scheme.{0}} (ρ : Z ⟶ W) i,
      (ρ ≫ φ) ⁻¹ᵁ D i = (ρ ≫ W.ι) ⁻¹ᵁ nonzeroLocus (s i) := fun ρ i => by
    rw [Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage, hφD]
  have : LocallyOfFiniteType (φ ≫ q) := by rw [hφ]; infer_instance
  have : LocallyOfFiniteType φ := locallyOfFiniteType_of_comp φ q
  have hr : Set.range π ⊆ Set.range W.ι := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hs.ge (Set.mem_univ y))
    exact ⟨⟨π y, Opens.mem_iSup.2 ⟨i, hi⟩⟩, rfl⟩
  have e := IsOpenImmersion.lift_fac W.ι π hr
  generalize IsOpenImmersion.lift W.ι π hr = ρ at e
  subst e
  obtain ⟨U, hU, hU'⟩ := exists_nhds_quasiFinite f W.ι q φ hφ _ ρ f₀ h D hD hD'
    (fun i => (key ρ i).symm ▸ hs' i) (⊥ : PrimeSpectrum K)
  obtain ⟨_, ⟨r, rfl⟩, hr1, hr2⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hU U.isOpen
  refine ⟨r, hr1, fun Y' π' f' h' => ?_⟩
  have : IsAffine (Scheme.Opens.toScheme (X := Spec (CommRingCat.of R))
    (PrimeSpectrum.basicOpen r)) := IsAffineOpen.Spec_basicOpen (R := CommRingCat.of R) r
  have : IsOpenImmersion (Scheme.Opens.ι (X := Spec (CommRingCat.of R))
    (PrimeSpectrum.basicOpen r)) := Scheme.Opens.instIsOpenImmersionι (X := Spec (CommRingCat.of R)) _
  obtain ⟨ρ', rfl, hρ'⟩ := exists_isAffineHom f W.ι q φ hφ
    (Scheme.Opens.ι (X := Spec (CommRingCat.of R)) (PrimeSpectrum.basicOpen r)) π' f' h' fun y => hU' (hr2 (by
    change (π' ≫ f) y ∈ _
    rw [h'.w]
    exact (f' y).2))
  simp only [← key]
  exact ⟨by rw [← Scheme.Hom.preimage_iSup, hD]; rfl, fun i => (hD' i).preimage _⟩
end GlobalTheory.AmpleNear
